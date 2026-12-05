module

public import HalfSpaceKPZ.Polymer.NarrowWedgePenalizedBlocks
public import HalfSpaceKPZ.Polymer.FullSpaceInitialBlockReward

/-! # Scalar full-space SHE tests with a continuous logarithmic initial profile -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- The actual physical initial density on one compact interval, with
continuous finite log profile in the rescaled spatial coordinate. -/
@[expose] def fullSHEContinuousInitialDensity (T L R : ℝ) (h : C(ℝ,ℝ)) (x : ℝ) : ℝ :=
  let σ := landscapeSHESpatialScale T
  let β := landscapeSHEInverseTemperature T
  (Icc (σ*L) (σ*R)).indicator (fun z ↦ exp (β*h (z/σ))) x

/-- Scalar SHE value at the origin started from that deterministic
density, in the same centered units as the finite interval tests. -/
@[expose] def fullSHEContinuousInitialReward (Z : ContinuousSHEVersion fullSHEKernelBound univ)
    {T : ℝ} (hT : 0 < T) (L R : ℝ) (h : C(ℝ,ℝ)) (ω : NoiseTests → ℝ) : ℝ :=
  let σ := landscapeSHESpatialScale T
  let β := landscapeSHEInverseTemperature T
  (log (∫ x in Icc (σ*L) (σ*R), exp (β*h (x/σ))*Z.kernel (fullSHEBlockSourceEndpoint hT x) ω)+
    T/24-log σ)/β

theorem measurable_fullSHEContinuousInitialReward (Z : ContinuousSHEVersion fullSHEKernelBound univ)
    (mZ : Measurable (Function.uncurry Z.kernel)) {T : ℝ} (hT : 0 < T) (L R : ℝ) (h : C(ℝ,ℝ)) :
    Measurable (fullSHEContinuousInitialReward Z hT L R h) := by
  have hEnd : Continuous (fullSHEBlockSourceEndpoint hT) := by unfold fullSHEBlockSourceEndpoint; fun_prop
  let σ := landscapeSHESpatialScale T
  let β := landscapeSHEInverseTemperature T
  have mK : Measurable (fun p : (NoiseTests → ℝ) × ℝ ↦ Z.kernel (fullSHEBlockSourceEndpoint hT p.2) p.1) :=
    mZ.comp ((hEnd.measurable.comp measurable_snd).prodMk measurable_fst)
  have mF : Measurable (fun z : ℝ ↦ exp (β*h (z/σ))) :=
    (continuous_exp.comp ((h.continuous.comp (continuous_id.div_const σ)).const_mul β)).measurable
  have mH : Measurable (fun p : (NoiseTests → ℝ) × ℝ ↦ exp (β*h (p.2/σ))) := mF.comp measurable_snd
  exact ((((mH.mul mK).stronglyMeasurable.integral_prod_right').measurable.log.add_const _).sub_const _).div_const _

/-- Time reflection gives exactly the corresponding continuous-profile
test of the terminal narrow-wedge random path. -/
theorem map_fullSHEContinuousInitialReward_eq_map_terminalProfileLogPartition
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    {T : ℝ} (hT : 0 < T) {L R : ℝ} (hLR : L < R) (h : C(ℝ,ℝ))
    (X : (NoiseTests → ℝ) → C(ℝ,ℝ)) (mX : Measurable X)
    (hX : ∀ᵐ ω ∂whiteNoiseLaw, ∀ z, X ω z = landscapeSHEHeight Z hT (narrowWedgeLandscapeEndpoint z) ω) :
    whiteNoiseLaw.map (fullSHEContinuousInitialReward Z hT L R h) =
      (whiteNoiseLaw.map X).map (terminalProfileLogPartition (landscapeSHEInverseTemperature T) L R h) := by
  obtain ⟨η,hη,hS⟩ := exists_measurePreserving_fullSHEBlockSource hT Z
  let σ := landscapeSHESpatialScale T
  let β := landscapeSHEInverseTemperature T
  have hσ : 0 < σ := landscapeSHESpatialScale_pos hT
  rw [← hη.map_eq,Measure.map_map (measurable_fullSHEContinuousInitialReward Z mZ hT L R h) hη.measurable]
  rw [hη.map_eq,Measure.map_map (measurable_terminalProfileLogPartition β L R h) mX]
  apply Measure.map_congr
  filter_upwards [hX,hS,Z.ae_pos_full] with ω hProfile hSource hp
  let f := X ω
  let K (x : ℝ) := exp (β*h (x/σ))*Z.kernel (fullSHEBlockSourceEndpoint hT x) (η ω)
  let A := ∫ z in Icc L R, exp (β*(f+h) z)
  let B := ∫ x in Icc (σ*L) (σ*R), K x
  let c := exp (T/24)*σ⁻¹
  have hc : 0 < c := mul_pos (exp_pos _) (inv_pos.mpr hσ)
  have hA : A = c*B := by
    unfold A c B
    rw [mul_assoc,← integral_scaled_block hσ,← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Icc
    intro z _
    have he : σ*z/σ = z := mul_div_cancel_left₀ _ hσ.ne'
    change exp (β*(f z+h z)) = exp (T/24)*K (σ*z)
    rw [mul_add,exp_add,show f z = _ from hProfile z,landscapeSHEHeight_exp Z hT _ (hp _)]
    unfold K
    rw [he,hSource]
    simp only [narrowWedgeLandscapeEndpoint]
    ring
  have hB : 0 < B := by
    have hApos := interval_integral_exp_pos hLR β (f+h)
    change 0 < A at hApos
    rw [hA] at hApos
    exact pos_of_mul_pos_right hApos hc.le
  change (log B+T/24-log σ)/β = log A/β
  rw [hA,log_mul hc.ne' hB.ne']
  unfold c
  rw [log_mul (exp_pos _).ne' (inv_pos.mpr hσ).ne',log_exp,log_inv]
  ring

end HalfSpaceKPZ.Polymer
