module

public import HalfSpaceKPZ.Polymer.OConnellYorHistoryOccupationTensor
public import HalfSpaceKPZ.Polymer.OConnellYorRescaledWick

/-! # Common affine noise coupling for all finite nonintersecting partitions -/

noncomputable section

public section

open Finset MeasureTheory Set
open scoped Classical NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

variable {m : ℕ} (a b : OYParticleConfiguration m)

private theorem isFiniteMeasure_historySimplex (k : ℕ) (s t : ℝ) :
    IsFiniteMeasure ((volume : Measure (Fin k → ℝ)).restrict (oyJumpSimplex k s t)) := by
  constructor
  rw [Measure.restrict_apply_univ]
  have hSub : oyJumpSimplex k s t ⊆ Set.pi univ (fun _ ↦ Icc s t) :=
    fun u hu i _ ↦ Ioo_subset_Icc_self (hu.2 i)
  exact (measure_mono hSub).trans_lt (isCompact_univ_pi fun _ : Fin k ↦ isCompact_Icc).measure_lt_top

/-- The actual multipath Wick mixture after applying the common affine
white-noise pullback to its history tests. -/
@[expose] def oyRescaledNonintersectingWickPartitionL2 (N : ℕ) (β : ℝ) (L : ℕ) (s t : ℝ) :
    Lp ℝ 2 whiteNoiseLaw :=
  (oyNonintersectingClockVolume a b L s t)⁻¹ • ∑ p : OYJumpHistory a b,
    ∫ u in oyJumpSimplex p.length s t, whiteNoiseWickExpL2 (oyDiffusiveNoisePullback N
      (oyHistoryNoiseTest β (oyJumpHistoryStrips a b L p) (oyPathTimes s t u)))

private theorem integrable_oyRescaledHistoryWickFamily {N : ℕ} (hN : 0 < N)
    (β : ℝ) (L : ℕ) (hL : ∀ i, b.level i ≤ L) (p : OYJumpHistory a b) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    IntegrableOn (fun u ↦ whiteNoiseWickExpL2 (oyDiffusiveNoisePullback N
      (oyHistoryNoiseTest β (oyJumpHistoryStrips a b L p) (oyPathTimes s t u)))) (oyJumpSimplex p.length s t) := by
  let ν := (volume : Measure (Fin p.length → ℝ)).restrict (oyJumpSimplex p.length s t)
  let _ : IsFiniteMeasure ν := isFiniteMeasure_historySimplex p.length s t
  have hν : ∀ᵐ u ∂ν, u ∈ oyJumpSimplex p.length s t :=
    ae_restrict_mem (isOpen_oyJumpSimplex p.length s t).measurableSet
  let T : Lp ℝ 2 whiteNoiseLaw →L[ℝ] Lp ℝ 2 whiteNoiseLaw :=
    (Lp.compMeasurePreservingₗᵢ ℝ _ (measurePreserving_oyDiffusiveNoiseReindex hN)).toContinuousLinearMap
  have hI := integrable_oyHistoryWickWeight β (oyJumpHistoryStrips a b L p)
    (injective_oyJumpHistoryStrips a b L hL p) hs hst ν hν
  exact (T.integrable_comp hI).congr (ae_of_all _ fun _ ↦ compMeasurePreserving_oyDiffusiveWickExp hN _)

/-- The affine multipath mixture is exactly the measure-preserving
reindexing of its original Wick mixture. -/
theorem oyRescaledNonintersectingWickPartitionL2_eq_compMeasurePreserving {N : ℕ} (hN : 0 < N)
    (β : ℝ) (L : ℕ) (hL : ∀ i, b.level i ≤ L) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    oyRescaledNonintersectingWickPartitionL2 a b N β L s t =
      Lp.compMeasurePreserving (oyDiffusiveNoiseReindex N) (measurePreserving_oyDiffusiveNoiseReindex hN)
        (oyNonintersectingWickPartitionL2 a b β L s t) := by
  let T : Lp ℝ 2 whiteNoiseLaw →L[ℝ] Lp ℝ 2 whiteNoiseLaw :=
    (Lp.compMeasurePreservingₗᵢ ℝ _ (measurePreserving_oyDiffusiveNoiseReindex hN)).toContinuousLinearMap
  change _ = T (oyNonintersectingWickPartitionL2 a b β L s t)
  unfold oyRescaledNonintersectingWickPartitionL2 oyNonintersectingWickPartitionL2
  rw [map_smul,map_sum]
  congr 1
  apply sum_congr rfl
  intro p _
  let ν := (volume : Measure (Fin p.length → ℝ)).restrict (oyJumpSimplex p.length s t)
  let _ : IsFiniteMeasure ν := isFiniteMeasure_historySimplex p.length s t
  have hν : ∀ᵐ u ∂ν, u ∈ oyJumpSimplex p.length s t :=
    ae_restrict_mem (isOpen_oyJumpSimplex p.length s t).measurableSet
  have hI := integrable_oyHistoryWickWeight β (oyJumpHistoryStrips a b L p)
    (injective_oyJumpHistoryStrips a b L hL p) hs hst ν hν
  rw [← T.integral_comp_comm hI]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ (compMeasurePreserving_oyDiffusiveWickExp hN _).symm)

/-- The normalized Brownian multipath partition on the common affine noise
agrees with the rescaled Wick mixture. -/
theorem ae_oyRescaledNonintersectingWickPartitionL2_eq_normalized {N : ℕ} (hN : 0 < N)
    (β : ℝ) (L : ℕ) (hL : ∀ i, b.level i ≤ L) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    ⇑(oyRescaledNonintersectingWickPartitionL2 a b N β L s t) =ᵐ[whiteNoiseLaw] fun ω ↦
      oyNonintersectingLinePartition β (oyBrownianLines (oyWhiteNoiseSample (oyDiffusiveNoiseReindex N ω))) L a b s t /
        (Real.exp (β^2*((m:ℝ)*(t-s))/2)*oyNonintersectingClockVolume a b L s t) := by
  let he := measurePreserving_oyDiffusiveNoiseReindex hN
  rw [oyRescaledNonintersectingWickPartitionL2_eq_compMeasurePreserving a b hN β L hL hs hst]
  exact (Lp.coeFn_compMeasurePreserving _ he).trans (he.quasiMeasurePreserving.ae_eq_comp
    (ae_oyNonintersectingWickPartitionL2_eq_normalized a b β L hL hs hst))

theorem orderedWienerCoefficient_oyRescaledNonintersectingWickPartitionL2 {N : ℕ} (hN : 0 < N)
    (β : ℝ) (L n : ℕ) (hL : ∀ i, b.level i ≤ L) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    orderedWienerCoefficient n (oyRescaledNonintersectingWickPartitionL2 a b N β L s t) =
      (oyNonintersectingClockVolume a b L s t)⁻¹ • ∑ p : OYJumpHistory a b,
        ∫ u in oyJumpSimplex p.length s t, orderedWickTest (oyDiffusiveNoisePullback N
          (oyHistoryNoiseTest β (oyJumpHistoryStrips a b L p) (oyPathTimes s t u))) n := by
  unfold oyRescaledNonintersectingWickPartitionL2
  rw [map_smul,map_sum]
  congr 1
  apply sum_congr rfl
  intro p _
  exact orderedWienerCoefficient_integral_whiteNoiseWickExpL2
    (integrable_oyRescaledHistoryWickFamily a b hN β L hL p hs hst) n

private theorem ae_oyDiffusiveHistoryNoiseTest_eq_occupation {N : ℕ} (hN : 0 < N) (β : ℝ) (L : ℕ)
    (p : OYJumpHistory a b) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) {u : Fin p.length → ℝ}
    (hu : u ∈ oyJumpSimplex p.length s t) :
    ⇑(oyDiffusiveNoisePullback N (oyHistoryNoiseTest β (oyJumpHistoryStrips a b L p) (oyPathTimes s t u))) =ᵐ[volume]
      (fun z ↦ oyHistoryOccupation (oyDiffusiveTemperature N*β) L p s t u (oyDiffusivePoint N z)) := by
  have hQP : QuasiMeasurePreserving (oyDiffusivePoint N) (volume : Measure (ℝ × ℝ)) volume :=
    ⟨(measurable_oyDiffusivePoint N).aemeasurable,
      by rw [map_volume_oyDiffusivePoint hN]; exact Measure.smul_absolutelyContinuous⟩
  filter_upwards [coeFn_oyDiffusiveNoisePullback N (oyHistoryNoiseTest β (oyJumpHistoryStrips a b L p)
    (oyPathTimes s t u)),hQP.ae_eq_comp (ae_oyHistoryNoiseTest_eq_occupation β L p hs hst hu)] with z h₁ h₂
  simp only [Function.comp_apply] at h₂
  rw [h₁,h₂,oyHistoryOccupation,oyHistoryOccupation,mul_assoc]

private theorem ae_integral_oyDiffusiveHistoryWickTest {N : ℕ} (hN : 0 < N) (β : ℝ) (L n : ℕ)
    (hL : ∀ i, b.level i ≤ L) (p : OYJumpHistory a b) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    ⇑((∫ u in oyJumpSimplex p.length s t, orderedWickTest (oyDiffusiveNoisePullback N
      (oyHistoryNoiseTest β (oyJumpHistoryStrips a b L p) (oyPathTimes s t u))) n) :
      OrderedWienerTests n).val =ᵐ[volume] fun z ↦
        ∫ u in oyJumpSimplex p.length s t, (orderedSimplex n).indicator
          (fun z' ↦ ∏ j, oyHistoryOccupation (oyDiffusiveTemperature N*β) L p s t u (oyDiffusivePoint N (z' j))) z := by
  let ν := (volume : Measure (Fin p.length → ℝ)).restrict (oyJumpSimplex p.length s t)
  let _ : IsFiniteMeasure ν := isFiniteMeasure_historySimplex p.length s t
  have hν : ∀ᵐ u ∂ν, u ∈ oyJumpSimplex p.length s t :=
    ae_restrict_mem (isOpen_oyJumpSimplex p.length s t).measurableSet
  let I (u : Fin p.length → ℝ) (z : ℝ × ℝ) :=
    oyHistoryOccupation (oyDiffusiveTemperature N*β) L p s t u (oyDiffusivePoint N z)
  have hI : Measurable (Function.uncurry I) :=
    (measurable_oyHistoryOccupation _ L p s t).comp
      (measurable_fst.prodMk ((measurable_oyDiffusivePoint N).comp measurable_snd))
  let P (u : Fin p.length → ℝ) :=
    oyDiffusiveNoisePullback N (oyHistoryNoiseTest β (oyJumpHistoryStrips a b L p) (oyPathTimes s t u))
  have cP : Continuous P := (continuous_oyDiffusiveNoisePullback hN).comp
    ((continuous_oyHistoryNoiseTest β (oyJumpHistoryStrips a b L p)).comp (continuous_oyPathTimes s t))
  exact ae_integral_orderedWickTest_eq_occupation ν P I cP hI
    (hν.mono fun _ hu ↦ ae_oyDiffusiveHistoryNoiseTest_eq_occupation a b hN β L p hs hst hu)
    (integrable_oyRescaledHistoryWickFamily a b hN β L hL p hs hst)

/-- In the common affine coordinates, the actual coefficients at every
order are represented by the corresponding rescaled occupation tensor. -/
theorem ae_orderedWienerCoefficient_oyRescaledNonintersectingWickPartitionL2 {N : ℕ} (hN : 0 < N)
    (β : ℝ) (L n : ℕ) (hL : ∀ i, b.level i ≤ L) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    ⇑(orderedWienerCoefficient n (oyRescaledNonintersectingWickPartitionL2 a b N β L s t)).val =ᵐ[volume]
      fun z ↦ (oyNonintersectingClockVolume a b L s t)⁻¹ * ∑ p : OYJumpHistory a b,
        ∫ u in oyJumpSimplex p.length s t, (orderedSimplex n).indicator
          (fun z' ↦ ∏ j, oyHistoryOccupation (oyDiffusiveTemperature N*β) L p s t u (oyDiffusivePoint N (z' j))) z := by
  rw [orderedWienerCoefficient_oyRescaledNonintersectingWickPartitionL2 a b hN β L n hL hs hst]
  simp only [Submodule.coe_smul,Submodule.coe_sum]
  let H (p : OYJumpHistory a b) : Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ)) :=
    (∫ u in oyJumpSimplex p.length s t, orderedWickTest (oyDiffusiveNoisePullback N
      (oyHistoryNoiseTest β (oyJumpHistoryStrips a b L p) (oyPathTimes s t u))) n).val
  let C := (oyNonintersectingClockVolume a b L s t)⁻¹
  change ⇑(C • ∑ p, H p) =ᵐ[(volume : Measure (Fin n → ℝ × ℝ))] _
  filter_upwards [Lp.coeFn_smul C (∑ p, H p),Lp.coeFn_fun_finsetSum univ H,
    ae_all_iff.mpr (fun p : OYJumpHistory a b ↦ ae_integral_oyDiffusiveHistoryWickTest a b hN β L n hL p hs hst)]
    with z hScale hSum hEach
  rw [hScale,Pi.smul_apply,smul_eq_mul,hSum]
  congr 1
  exact sum_congr rfl (fun p _ ↦ hEach p)

/-- The actual coefficient on an ordered interior tuple is the corresponding
Poisson bridge occupation expectation on the common affine lattice. -/
theorem ae_orderedWienerCoefficient_oyRescaledNonintersectingWickPartitionL2_eq_poissonBridge
    {N : ℕ} (hN : 0 < N) {r : ℕ} (β : ℝ) (L : ℕ) (hL : ∀ i, b.level i ≤ L)
    {t : ℝ} (ht : 0 < t) {rate : ℝ≥0} (hR : 0 < rate) :
    ∀ᵐ z ∂(volume : Measure (Fin (r+1) → ℝ × ℝ)),
      z ∈ orderedSimplex (r+1) → (∀ j, (z j).2 ∈ Ioo 0 t) →
        (orderedWienerCoefficient (r+1) (oyRescaledNonintersectingWickPartitionL2 a b N β L 0 t)).val z =
          ∑ c : Fin (r+1) → ↥(oyBoundedConfigurations m L),
            (∏ j, (oyDiffusiveTemperature N*β)*oyConfigurationStripOccupation L
              (c j).val (oyDiffusivePoint N (z j)).1) *
              oyPoissonNonintersectingBridgeCylinderMass rate (fun j ↦ (z j).2) t a b (fun j ↦ (c j).val) := by
  filter_upwards [ae_orderedWienerCoefficient_oyRescaledNonintersectingWickPartitionL2
    a b hN β L (r+1) hL le_rfl ht] with z hz hzOrder hzInt
  rw [hz]
  simp only [indicator_of_mem hzOrder]
  exact normalizedHistoryOccupation_eq_poissonBridge (oyDiffusiveTemperature N*β) L hL ht hR
    (fun j ↦ oyDiffusivePoint N (z j))
    (show StrictMono (fun j ↦ (z j).2) from hzOrder).monotone hzInt

end HalfSpaceKPZ.Polymer
