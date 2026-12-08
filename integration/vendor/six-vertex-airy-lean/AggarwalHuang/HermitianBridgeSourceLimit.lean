import AggarwalHuang.HermitianBridgeSourceMixture
import AggarwalHuang.ShrinkingBallProbabilityLimit
import AggarwalHuang.ContinuousMixtureDirac
import AggarwalHuang.HermitianChordInterval
import AggarwalHuang.DysonSourceIntervalLimit

/-!
# An actual compactly supported random source for the bridge marginal

Terminal spectral neighborhoods shrink to the prescribed endpoint.
Continuity of the bridge marginal identifies their observation limit.
Compactness of the actual chord-spectrum distributions gives an exact
Dyson-mixture representation, including the original source interval.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory Metric
open SixVertexJams SixVertexJams.Dyson
open scoped ENNReal Topology

noncomputable section

theorem ae_conditionedHermitianTerminalSpectrumLaw_dist_lt {n : ℕ} {T : ℝ} (hT : 0 < T)
    (X : HermitianCoordinates n) (z : closedChamber n) (r : ℝ) (hr : 0 < r) :
    ∀ᵐ v ∂(conditionedHermitianTerminalSpectrumLaw hT X z r hr : Measure (closedChamber n)),dist v z < r := by
  have hSet : MeasurableSet {v : closedChamber n | dist v z < r} :=
    measurableSet_lt (continuous_id.dist continuous_const).measurable measurable_const
  apply (ae_map_iff (continuous_hermitianTerminalSpectrum X).measurable.aemeasurable hSet).mpr
  have hBall : MeasurableSet ((fun v : HermitianCoordinates n => hermitianCoordinateSpectrum (X+v)) ⁻¹' ball z.val r) :=
    isOpen_ball.measurableSet.preimage
      (continuous_hermitianCoordinateSpectrum.comp (continuous_const.add continuous_id)).measurable
  have hAE : ∀ᵐ v ∂(conditionedHermitianTerminalLaw hT X z r hr : Measure (HermitianCoordinates n)),
      hermitianCoordinateSpectrum (X+v) ∈ ball z.val r := ae_cond_mem hBall
  exact hAE.mono fun _ hv => mem_ball.mp hv

theorem tendsto_conditionedHermitianTerminalSpectrumLaw {n : ℕ} {T : ℝ} (hT : 0 < T)
    (X : HermitianCoordinates n) (z : closedChamber n) :
    Tendsto (fun j : ℕ => conditionedHermitianTerminalSpectrumLaw hT X z
      (1/((j:ℝ)+1)) (by positivity)) atTop (𝓝 (diracProba z)) :=
  tendsto_probabilityMeasure_dirac_of_ae_dist_lt _ z _ tendsto_one_div_add_atTop_nhds_zero_nat
    (fun j => ae_conditionedHermitianTerminalSpectrumLaw_dist_lt hT X z _ (by positivity))

/-- The actual conditioned chord mixtures converge to the prescribed
bridge marginal, with no conditional-law selection premise. -/
theorem tendsto_dysonSourceMixture_hermitianBridgeApproxSourceLaw {n : ℕ} {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (X : HermitianCoordinates n) (z : closedChamber n) :
    Tendsto (fun j : ℕ => dysonSourceMixture (div_pos (mul_pos hs ht) (add_pos hs ht))
      (hermitianBridgeApproxSourceLaw hs ht X z (1/((j:ℝ)+1)) (by positivity))) atTop
      (𝓝 (hermitianBridgeObservationFamily hs ht X z)) := by
  let K := hermitianBridgeObservationFamily hs ht X
  have hK : Continuous K := continuous_hermitianBridgeObservationFamily hs ht X
  have h := ((continuous_continuousProbabilityMixture K hK).tendsto (diracProba z)).comp
    (tendsto_conditionedHermitianTerminalSpectrumLaw (add_pos hs ht) X z)
  rw [continuousProbabilityMixture_dirac K hK z] at h
  exact h.congr (fun j => (dysonSourceMixture_hermitianBridgeApproxSourceLaw_eq_observation
    hs ht X z (1/((j:ℝ)+1)) (by positivity)).symm)

/-- Every bridge observation is an actual Dyson mixture over a compact
random source distribution. -/
theorem exists_compact_dysonSourceMixture_eq_bridgeObservation {n : ℕ} {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (X : HermitianCoordinates n) (z : closedChamber n) :
    ∃ (R : ProbabilityMeasure (closedChamber n)) (C : Set (closedChamber n)),IsCompact C ∧
      (∀ᵐ v ∂(R : Measure (closedChamber n)),v ∈ C) ∧
      dysonSourceMixture (div_pos (mul_pos hs ht) (add_pos hs ht)) R=
        hermitianBridgeObservationFamily hs ht X z := by
  obtain ⟨C,hC,hSupport⟩ := exists_compact_hermitianBridgeApproxSource_support hs ht X z
  let R (j : ℕ) := hermitianBridgeApproxSourceLaw hs ht X z (1/((j:ℝ)+1)) (by positivity)
  have hCompact (j : ℕ) : ∀ᵐ v ∂(R j : Measure (closedChamber n)),v ∈ C := by
    apply hSupport (1/((j:ℝ)+1)) (by positivity)
    exact (div_le_one (by positivity : 0 < (j:ℝ)+1)).mpr (by linarith only [Nat.cast_nonneg (α := ℝ) j])
  obtain ⟨S,hSC,hLaw⟩ := exists_compact_dysonSourceMixture_limit
    (div_pos (mul_pos hs ht) (add_pos hs ht)) R hC hCompact
      (tendsto_dysonSourceMixture_hermitianBridgeApproxSourceLaw hs ht X z)
  exact ⟨S,C,hC,hSC,hLaw⟩

theorem ae_hermitianBridgeApproxSourceLaw_mem_enlarged_interval {n : ℕ} {s t a b : ℝ}
    (hs : 0 < s) (ht : 0 < t) (X : HermitianCoordinates n) (z : closedChamber n)
    (hX : ∀ i,hermitianCoordinateSpectrum X i ∈ Icc a b) (hZ : ∀ i,z.val i ∈ Icc a b)
    (r : ℝ) (hr : 0 < r) :
    ∀ᵐ v ∂(hermitianBridgeApproxSourceLaw hs ht X z r hr : Measure (closedChamber n)),
      ∀ i,v.val i ∈ Icc (a-r) (b+r) := by
  have hSet : MeasurableSet {v : closedChamber n | ∀ i,v.val i ∈ Icc (a-r) (b+r)} := by
    have hEq : {v : closedChamber n | ∀ i,v.val i ∈ Icc (a-r) (b+r)}=
        ⋂ i : Fin n,{v : closedChamber n | v.val i ∈ Icc (a-r) (b+r)} := by ext v; simp
    rw [hEq]
    exact MeasurableSet.iInter fun i => measurableSet_Icc.preimage
      ((continuous_apply i).comp continuous_subtype_val).measurable
  apply (ae_map_iff (continuous_hermitianChordSpectrum s t X).measurable.aemeasurable hSet).mpr
  have hBall : MeasurableSet ((fun v : HermitianCoordinates n => hermitianCoordinateSpectrum (X+v)) ⁻¹' ball z.val r) :=
    isOpen_ball.measurableSet.preimage
      (continuous_hermitianCoordinateSpectrum.comp (continuous_const.add continuous_id)).measurable
  have hAE : ∀ᵐ v ∂(conditionedHermitianTerminalLaw (add_pos hs ht) X z r hr : Measure (HermitianCoordinates n)),
      hermitianCoordinateSpectrum (X+v) ∈ ball z.val r := ae_cond_mem hBall
  exact hAE.mono fun v hv i =>
    hermitianChordSpectrum_mem_Icc_of_terminal_dist_lt hs ht hr.le X v z.val hX hZ (mem_ball.mp hv) i

/-- The actual limiting source remains in the original endpoint
spectral interval, with its compact support and exact mixture identity. -/
theorem exists_compact_interval_dysonSourceMixture_eq_bridgeObservation {n : ℕ} {s t a b : ℝ}
    (hs : 0 < s) (ht : 0 < t) (X : HermitianCoordinates n) (z : closedChamber n)
    (hX : ∀ i,hermitianCoordinateSpectrum X i ∈ Icc a b) (hZ : ∀ i,z.val i ∈ Icc a b) :
    ∃ (R : ProbabilityMeasure (closedChamber n)) (C : Set (closedChamber n)),IsCompact C ∧
      (∀ᵐ v ∂(R : Measure (closedChamber n)),v ∈ C) ∧
      (∀ᵐ v ∂(R : Measure (closedChamber n)),∀ i,v.val i ∈ Icc a b) ∧
      dysonSourceMixture (div_pos (mul_pos hs ht) (add_pos hs ht)) R=
        hermitianBridgeObservationFamily hs ht X z := by
  obtain ⟨C,hC,hSupport⟩ := exists_compact_hermitianBridgeApproxSource_support hs ht X z
  let R (j : ℕ) := hermitianBridgeApproxSourceLaw hs ht X z (1/((j:ℝ)+1)) (by positivity)
  have hCompact (j : ℕ) : ∀ᵐ v ∂(R j : Measure (closedChamber n)),v ∈ C := by
    apply hSupport (1/((j:ℝ)+1)) (by positivity)
    exact (div_le_one (by positivity : 0 < (j:ℝ)+1)).mpr (by linarith only [Nat.cast_nonneg (α := ℝ) j])
  have hInterval (j : ℕ) : ∀ᵐ v ∂(R j : Measure (closedChamber n)),
      ∀ i,v.val i ∈ Icc (a-1/((j:ℝ)+1)) (b+1/((j:ℝ)+1)) :=
    ae_hermitianBridgeApproxSourceLaw_mem_enlarged_interval hs ht X z hX hZ _ (by positivity)
  obtain ⟨S,hSC,hSI,hLaw⟩ := exists_compact_dysonSourceMixture_limit_with_interval
    (div_pos (mul_pos hs ht) (add_pos hs ht)) R hC hCompact a b
    (fun j => 1/((j:ℝ)+1)) tendsto_one_div_add_atTop_nhds_zero_nat hInterval
      (tendsto_dysonSourceMixture_hermitianBridgeApproxSourceLaw hs ht X z)
  exact ⟨S,C,hC,hSC,hSI,hLaw⟩

end
end AggarwalHuang
