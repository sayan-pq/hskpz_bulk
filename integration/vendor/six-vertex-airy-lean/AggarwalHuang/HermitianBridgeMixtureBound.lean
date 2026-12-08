import AggarwalHuang.HermitianDysonJoint
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Uniform deformed Dyson bounds transfer to bridge marginals
-/

namespace AggarwalHuang

open Filter MeasureTheory Metric Set
open SixVertexJams.Dyson
open scoped ENNReal Topology

noncomputable section

theorem dysonBridgeMarginal_rectangle_le {n : ℕ} {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (X : HermitianCoordinates n) {E F : Set (Fin n → ℝ)} (hE : MeasurableSet E)
    (hF : MeasurableSet F) (q : ℝ≥0∞)
    (hBound : ∀ z, hermitianCoordinateSpectrum (X+z) ∈ F →
      dysonMotionMeasure (s*t/(s+t)) (hermitianChordSpectrum s t X z) E ≤ q) :
    (∫⁻ z in F, ∫⁻ y in E, ENNReal.ofReal (dysonBridgeDensity s t (hermitianCoordinateSpectrum X) y z)
      ∂((volume : Measure (Fin n → ℝ)).restrict (strictChamber n))
      ∂dysonMotionMeasure (s+t) ⟨hermitianCoordinateSpectrum X,monotone_finiteIncreasingEigenvalues _⟩) ≤
      q*dysonMotionMeasure (s+t) ⟨hermitianCoordinateSpectrum X,monotone_finiteIncreasingEigenvalues _⟩ F := by
  rw [← hermitian_twoIncrementSpectra_rectangle hs ht X hE hF, map_twoIncrementSpectra_eq_regressed hs ht]
  let μ := gaussianCoordinateMeasure (HermitianCoordinate n) (s*t/(s+t))
  let ν := gaussianCoordinateMeasure (HermitianCoordinate n) (s+t)
  let φ (a : HermitianCoordinates n) := hermitianCoordinateSpectrum (X+a)
  let x : closedChamber n := ⟨hermitianCoordinateSpectrum X,monotone_finiteIncreasingEigenvalues _⟩
  have hφ : Measurable φ :=
    (continuous_hermitianCoordinateSpectrum.comp (continuous_const.add continuous_id)).measurable
  change (μ.prod ν).map (regressedSpectra s t X) (E ×ˢ F) ≤ q*dysonMotionMeasure (s+t) x F
  rw [Measure.map_apply (continuous_regressedSpectra s t X).measurable (hE.prod hF),
    Measure.prod_apply_symm ((hE.prod hF).preimage (continuous_regressedSpectra s t X).measurable)]
  have hμ (z : HermitianCoordinates n) :
      μ ((fun a => (a,z)) ⁻¹' (regressedSpectra s t X ⁻¹' (E ×ˢ F))) ≤
      (φ ⁻¹' F).indicator (fun _ => q) z := by
    by_cases hz : z ∈ φ ⁻¹' F
    · rw [indicator_of_mem hz]
      let ψ (a : HermitianCoordinates n) := hermitianCoordinateSpectrum (X+(s/(s+t)) • z+a)
      have hψ : Measurable ψ :=
        (continuous_hermitianCoordinateSpectrum.comp (continuous_const.add continuous_id)).measurable
      have hEq : (fun a => (a,z)) ⁻¹' (regressedSpectra s t X ⁻¹' (E ×ˢ F)) = ψ ⁻¹' E := by
        ext a
        change (ψ a ∈ E ∧ z ∈ φ ⁻¹' F) ↔ ψ a ∈ E
        simp only [hz,and_true]
      have h := gaussianCoordinateMeasure_map_add_spectrum
        (div_pos (mul_pos hs ht) (add_pos hs ht)) (X+(s/(s+t)) • z)
      change μ.map ψ = dysonMotionMeasure (s*t/(s+t)) (hermitianChordSpectrum s t X z) at h
      rw [hEq,← Measure.map_apply hψ hE,h]
      exact hBound z hz
    · rw [indicator_of_notMem hz]
      have hEq : (fun a => (a,z)) ⁻¹' (regressedSpectra s t X ⁻¹' (E ×ˢ F)) = ∅ := by
        ext a
        change (_ ∧ z ∈ φ ⁻¹' F) ↔ False
        simp only [hz,and_false]
      rw [hEq,measure_empty]
  apply (lintegral_mono hμ).trans
  rw [lintegral_indicator (hF.preimage hφ),lintegral_const,Measure.restrict_apply_univ,
    ← Measure.map_apply hφ hF]
  have hν : ν.map φ = dysonMotionMeasure (s+t) x :=
    gaussianCoordinateMeasure_map_add_spectrum (add_pos hs ht) X
  rw [hν,mul_comm]

theorem dysonMotionMeasure_ball_pos {n : ℕ} {T : ℝ} (hT : 0 < T) (x y : closedChamber n)
    {r : ℝ} (hr : 0 < r) : 0 < dysonMotionMeasure T x (ball y.val r) := by
  let B := ball y.val r ∩ strictChamber n
  have hB : IsOpen B := isOpen_ball.inter (isOpen_strictChamber n)
  have hApprox : ∀ᶠ k : ℕ in atTop, (strictBridgeEndpointApprox y k).val ∈ ball y.val r :=
    (tendsto_strictBridgeEndpointApprox y).eventually (ball_mem_nhds _ hr)
  obtain ⟨k,hk⟩ := hApprox.exists
  have hVol : 0 < (volume : Measure (Fin n → ℝ)) B :=
    hB.measure_pos volume ⟨_,hk,(strictBridgeEndpointApprox y k).property⟩
  change 0 < ((volume.restrict (strictChamber n)).withDensity
    (fun z => ENNReal.ofReal (chamberHeatDensity T x.val z))) (ball y.val r)
  rw [withDensity_apply _ isOpen_ball.measurableSet,Measure.restrict_restrict isOpen_ball.measurableSet]
  by_contra! h
  have hZero := (lintegral_eq_zero_iff
    (measurable_chamberHeatDensity hT x.val).ennreal_ofReal).mp (nonpos_iff_eq_zero.mp h)
  have hPos : ∀ᵐ z ∂(volume : Measure (Fin n → ℝ)).restrict B,
      0 < ENNReal.ofReal (chamberHeatDensity T x.val z) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure (Fin n → ℝ))) hB.measurableSet] with z hz
    have hz' : StrictMono z := hz.2
    rw [ENNReal.ofReal_pos,chamberHeatDensity]
    exact mul_pos (normalizedHeatKernel_pos_of_monotone hT x.property hz'.monotone)
      (sq_pos_of_ne_zero (Matrix.det_vandermonde_ne_zero_iff.mpr hz'.injective))
  have hAll : ∀ᵐ z ∂(volume : Measure (Fin n → ℝ)).restrict B, False :=
    (hZero.and hPos).mono fun z ⟨h₀,h₁⟩ => h₁.ne' h₀
  rw [ae_iff] at hAll
  simp only [not_false_eq_true,setOf_true,Measure.restrict_apply_univ] at hAll
  exact hVol.ne' hAll

set_option maxHeartbeats 600000 in
/-- A bound uniform over terminal matrices in a neighborhood of a
given endpoint also bounds the bridge marginal at that endpoint. -/
theorem dysonBridgeMarginal_le_of_nearby_matrices {n : ℕ} {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (X : HermitianCoordinates n) (y : closedChamber n)
    {E : Set (Fin n → ℝ)} (hE : IsOpen E) (q : ℝ≥0∞) {R : ℝ} (hR : 0 < R)
    (hBound : ∀ z, hermitianCoordinateSpectrum (X+z) ∈ ball y.val R →
      dysonMotionMeasure (s*t/(s+t)) (hermitianChordSpectrum s t X z) E ≤ q) :
    dysonBridgeMarginalMeasure s t
      ⟨hermitianCoordinateSpectrum X,monotone_finiteIncreasingEigenvalues _⟩ y E ≤ q := by
  let x : closedChamber n := ⟨hermitianCoordinateSpectrum X,monotone_finiteIncreasingEigenvalues _⟩
  let P := dysonMotionMeasure (s+t) x
  haveI : IsProbabilityMeasure P := dysonMotionMeasure_isProbability (add_pos hs ht) x
  change dysonBridgeMarginalMeasure s t x y E ≤ q
  apply le_of_not_gt
  intro h
  obtain ⟨q',hq,hq'⟩ := exists_between (α := ℝ≥0∞) h
  let F (z : closedChamber n) : closedChamber n × closedChamber n := (x,z)
  have hF : Continuous F := by
    dsimp only [F]
    exact continuous_const.prodMk continuous_id
  have hC : Continuous (fun z : closedChamber n => dysonBridgeMarginalLaw hs ht x z) := by
    change Continuous ((fun p : closedChamber n × closedChamber n =>
      dysonBridgeMarginalLaw hs ht p.1 p.2) ∘ F)
    exact (continuous_dysonBridgeMarginalLaw (n := n) hs ht).comp hF
  have hPort : dysonBridgeMarginalMeasure s t x y E ≤
      (𝓝 y).liminf (fun z : closedChamber n => dysonBridgeMarginalMeasure s t x z E) :=
    ProbabilityMeasure.le_liminf_measure_open_of_tendsto (hC.tendsto y) hE
  have hEv : ∀ᶠ z in 𝓝 y, q' < dysonBridgeMarginalMeasure s t x z E :=
    eventually_lt_of_lt_liminf (hq'.trans_le hPort)
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp hEv
  let B := ball y.val (min r R)
  let K (z : Fin n → ℝ) :=
    ∫⁻ w in E, ENNReal.ofReal (dysonBridgeDensity s t x.val w z)
      ∂((volume : Measure (Fin n → ℝ)).restrict (strictChamber n))
  have hB : MeasurableSet B := isOpen_ball.measurableSet
  have hBP : 0 < P B := dysonMotionMeasure_ball_pos (add_pos hs ht) x y (lt_min hr hR)
  have hLow : q'*P B ≤ ∫⁻ z in B, K z ∂P := by
    have hConst : (∫⁻ z in B, q' ∂P) = q'*P B := by
      rw [lintegral_const,Measure.restrict_apply_univ]
    rw [← hConst]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := P) hB,
      (ae_mem_strictChamber_dysonMotionMeasure (s+t) x).filter_mono
        (ae_mono Measure.restrict_le_self)] with z hz hz'
    let z' : closedChamber n := ⟨z,(show StrictMono z from hz').monotone⟩
    have hDist : dist z' y < r := ((mem_ball.mp hz).trans_le (min_le_left _ _))
    have hh := hb hDist
    rw [dysonBridgeDensity_apply _ _ hE.measurableSet] at hh
    change q' < K z at hh
    exact hh.le
  have hUp : (∫⁻ z in B, K z ∂P) ≤ q*P B :=
    dysonBridgeMarginal_rectangle_le hs ht X hE.measurableSet hB q
      (fun z hz => hBound z (ball_subset_ball (min_le_right _ _) hz))
  exact (not_lt_of_ge (hLow.trans hUp))
    (by
      rw [mul_comm q', mul_comm q]
      exact ENNReal.mul_lt_mul_right hBP.ne' (measure_ne_top P B) hq)

end

end AggarwalHuang
