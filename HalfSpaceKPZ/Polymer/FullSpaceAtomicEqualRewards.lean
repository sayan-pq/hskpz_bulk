module

public import HalfSpaceKPZ.Polymer.FullSpaceBlockLimitFromContinuousProfiles
import HalfSpaceKPZ.Polymer.LandscapeParabolicShear

/-! # The exact two-terminal covariance can be tested at equal rewards -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private theorem fullSHEAtomicLaplace_eq_height_integral {ι : Type*} [Fintype ι]
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) {T : ℝ} (hT : 0 < T) (y b : ι → ℝ) :
    fullSHEAtomicLaplace Z hT y b = ∫ ω, exp (-∑ i, exp (landscapeSHEInverseTemperature T*
      (landscapeSHEHeight Z hT (narrowWedgeLandscapeEndpoint (y i)) ω-b i))) ∂whiteNoiseLaw := by
  unfold fullSHEAtomicLaplace
  apply integral_congr_ae
  filter_upwards [Z.ae_pos_full] with ω hp
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_sub,Real.exp_sub,Real.exp_sub,landscapeSHEHeight_exp Z hT _ (hp _)]
  simp only [narrowWedgeLandscapeEndpoint,sub_zero,mul_one]
  ring

private theorem measurable_heightAtomicTest {ι : Type*} [Fintype ι]
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    {T : ℝ} (hT : 0 < T) (y b : ι → ℝ) :
    Measurable (fun ω ↦ exp (-∑ i, exp (landscapeSHEInverseTemperature T*
      (landscapeSHEHeight Z hT (narrowWedgeLandscapeEndpoint (y i)) ω-b i)))) := by
  apply Measurable.exp
  apply Measurable.neg
  apply Finset.measurable_sum
  intro i _
  apply Measurable.exp
  apply Measurable.const_mul
  apply Measurable.sub_const
  let e := bulkRescaledEndpoints hT 0 (narrowWedgeLandscapeEndpoint (y i))
  have mK : Measurable (Z.kernel e) := mZ.comp measurable_prodMk_left
  change Measurable (fun ω ↦ (log (Z.kernel e ω)+T*(1-0)/24)/landscapeSHEInverseTemperature T)
  exact (mK.log.add_const _).div_const _

/-- Spatial translation preserves atomic Laplace values when the
thresholds are translated in parabolically corrected coordinates. -/
theorem fullSHEAtomicLaplace_shift {ι : Type*} [Fintype ι]
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    {T : ℝ} (hT : 0 < T) (y b : ι → ℝ) (a : ℝ) :
    fullSHEAtomicLaplace Z hT (fun i ↦ y i+a) (fun i ↦ b i+(y i)^2-(y i+a)^2) =
      fullSHEAtomicLaplace Z hT y b := by
  obtain ⟨η,hη,hP⟩ := exists_measurePreserving_landscapeParabolicSHEHeight_shear Z hT a 0
  let Y (i : ι) := y i+a
  let B (i : ι) := b i+(y i)^2-(y i+a)^2
  let β := landscapeSHEInverseTemperature T
  let F (Y B : ι → ℝ) (ω : NoiseTests → ℝ) := exp (-∑ i, exp (β*
    (landscapeSHEHeight Z hT (narrowWedgeLandscapeEndpoint (Y i)) ω-B i)))
  have mF : Measurable (F Y B) := measurable_heightAtomicTest Z mZ hT Y B
  rw [fullSHEAtomicLaplace_eq_height_integral,fullSHEAtomicLaplace_eq_height_integral]
  change (∫ ω, F Y B ω ∂whiteNoiseLaw) = ∫ ω, F y b ω ∂whiteNoiseLaw
  rw [show (∫ ω, F Y B ω ∂whiteNoiseLaw) = ∫ ω, F Y B (η ω) ∂whiteNoiseLaw from by
    have hm := integral_map (μ := whiteNoiseLaw) hη.measurable.aemeasurable mF.aestronglyMeasurable
    rw [hη.map_eq] at hm
    exact hm]
  apply integral_congr_ae
  filter_upwards [hP] with ω hw
  have hShear (i : ι) : spatialAffineSHEEndpoint 1 a 0 (narrowWedgeLandscapeEndpoint (y i)) =
      narrowWedgeLandscapeEndpoint (Y i) := by
    apply Subtype.ext
    simp [Y,spatialAffineSHEEndpoint,spatialAffineOnTime,narrowWedgeLandscapeEndpoint]
  have hHeight (i : ι) : landscapeSHEHeight Z hT (narrowWedgeLandscapeEndpoint (Y i)) (η ω)-B i =
      landscapeSHEHeight Z hT (narrowWedgeLandscapeEndpoint (y i)) ω-b i := by
    have hh := hw (narrowWedgeLandscapeEndpoint (y i))
    rw [hShear i] at hh
    unfold landscapeParabolicSHEHeight at hh
    have hc (x : ℝ) : landscapeParabolicCost (narrowWedgeLandscapeEndpoint x) = x ^ 2 := by
      norm_num [landscapeParabolicCost,narrowWedgeLandscapeEndpoint]
    simp only [hc] at hh
    dsimp only [B,Y] at hh ⊢
    linarith
  simp only [F,hHeight]

/-- It is enough to prove the mixed covariance limit when the two
physical terminal rewards are equal. The required translated positions
remain ordered, and have exactly the original parabolic thresholds. -/
theorem tendsto_fullSHEAtomicLaplace_two_covariance_of_equalRewards
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (T : ℕ → ℝ) (hT : ∀ n, 0 < T n)
    (hEqual : ∀ (z : Fin 2 → ℝ) (c : ℝ), z 0 < z 1 →
      Tendsto (fun n ↦ fullSHEAtomicLaplace Z (hT n) z (fun _ ↦ c) -
        ∏ i : Fin 2, fullSHEAtomicLaplace Z (hT n) (fun _ : Fin 1 ↦ z i) (fun _ ↦ c)) atTop
          (𝓝 (extendedAiryGapFunction z (fun i ↦ c+(z i)^2) -
            ∏ i : Fin 2, cdf gueTracyWidomMeasure (c+(z i)^2))))
    (y b : Fin 2 → ℝ) (hy : y 0 < y 1) :
    Tendsto (fun n ↦ fullSHEAtomicLaplace Z (hT n) y b -
      ∏ i : Fin 2, fullSHEAtomicLaplace Z (hT n) (fun _ : Fin 1 ↦ y i) (fun _ ↦ b i)) atTop
        (𝓝 (extendedAiryGapFunction y (fun i ↦ b i+(y i)^2) -
          ∏ i : Fin 2, cdf gueTracyWidomMeasure (b i+(y i)^2))) := by
  let a := (b 1-b 0)/(2*(y 1-y 0))
  let z (i : Fin 2) := y i+a
  let c := b 0+(y 0)^2-(z 0)^2
  have hDen : 2*(y 1-y 0) ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr hy.ne')
  have ha : a*(2*(y 1-y 0)) = b 1-b 0 := div_mul_cancel₀ _ hDen
  have hThreshold (i : Fin 2) : b i+(y i)^2-(z i)^2 = c := by
    fin_cases i
    · rfl
    · change b 1+(y 1)^2-(y 1+a)^2 = b 0+(y 0)^2-(y 0+a)^2
      nlinarith only [ha]
  have hY (i : Fin 2) : c+(z i)^2 = b i+(y i)^2 := by linarith [hThreshold i]
  have hTarget : extendedAiryGapFunction z (fun i ↦ c+(z i)^2) -
      ∏ i : Fin 2, cdf gueTracyWidomMeasure (c+(z i)^2) =
      extendedAiryGapFunction y (fun i ↦ b i+(y i)^2) -
        ∏ i : Fin 2, cdf gueTracyWidomMeasure (b i+(y i)^2) := by
    simp_rw [hY]
    rw [extendedAiryGapFunction_shift_times y _ a]
  have hJoint (n : ℕ) : fullSHEAtomicLaplace Z (hT n) z (fun _ ↦ c) = fullSHEAtomicLaplace Z (hT n) y b := by
    have h := fullSHEAtomicLaplace_shift Z mZ (hT n) y b a
    change fullSHEAtomicLaplace Z (hT n) z (fun i ↦ b i+(y i)^2-(z i)^2) = _ at h
    simp_rw [hThreshold] at h
    exact h
  have hMarg (n : ℕ) (i : Fin 2) : fullSHEAtomicLaplace Z (hT n) (fun _ : Fin 1 ↦ z i) (fun _ ↦ c) =
      fullSHEAtomicLaplace Z (hT n) (fun _ : Fin 1 ↦ y i) (fun _ ↦ b i) := by
    have h := fullSHEAtomicLaplace_shift Z mZ (hT n) (fun _ : Fin 1 ↦ y i) (fun _ ↦ b i) a
    change fullSHEAtomicLaplace Z (hT n) (fun _ : Fin 1 ↦ z i)
      (fun _ ↦ b i+(y i)^2-(z i)^2) = _ at h
    rw [hThreshold i] at h
    exact h
  have hz : z 0 < z 1 := by dsimp [z]; linarith
  have h := hEqual z c hz
  rw [hTarget] at h
  simpa only [hJoint,hMarg] using h

/-- A continuous-profile source input restricted to two equal-height
blocks suffices for the arbitrary two-terminal covariance. -/
theorem tendsto_fullSHEAtomicLaplace_two_covariance_of_equalRewardPenalizedProfiles
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (hLaw : FullSHEAiryCrossoverLaw Z)
    (T : ℕ → ℝ) (hT : ∀ n, 0 < T n) (hScale : Tendsto T atTop atTop)
    (hProfiles : ∀ (z : Fin 2 → ℝ) (c : ℝ), z 0 < z 1 → ∀ j k : ℕ,
      FullSHEInitialContinuousProfileLimit Z T hT (z 0-twoBlockRadius z j) (z 1+twoBlockRadius z j)
        (penalizedBlockProfile (twoBlockRadius z j) k z (fun _ ↦ c)))
    (y b : Fin 2 → ℝ) (hy : y 0 < y 1) :
    Tendsto (fun n ↦ fullSHEAtomicLaplace Z (hT n) y b -
      ∏ i : Fin 2, fullSHEAtomicLaplace Z (hT n) (fun _ : Fin 1 ↦ y i) (fun _ ↦ b i)) atTop
        (𝓝 (extendedAiryGapFunction y (fun i ↦ b i+(y i)^2) -
          ∏ i : Fin 2, cdf gueTracyWidomMeasure (b i+(y i)^2))) := by
  apply tendsto_fullSHEAtomicLaplace_two_covariance_of_equalRewards Z mZ T hT ?_ y b hy
  intro z c hz
  exact tendsto_fullSHEAtomicLaplace_two_covariance_of_penalizedProfiles Z mZ hLaw T hT hScale z
    (fun _ ↦ c) hz (hProfiles z c hz)

end HalfSpaceKPZ.Polymer
