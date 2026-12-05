module

public import HalfSpaceKPZ.Polymer.NarrowWedgeBlockLaplace
import HalfSpaceKPZ.Polymer.LandscapeTimeReversal

/-! # One-point initial-data tests for the actual full-space SHE -/

noncomputable section
public section

open Finset Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- A physical source point at time zero and target at the origin at time
`T`. -/
@[expose] def fullSHEBlockSourceEndpoint {T : ℝ} (hT : 0<T) (x : ℝ) : SHEEndpointDomain univ :=
  ⟨((x,0),(0,T)),mem_univ _,mem_univ _,hT⟩

/-- The one-point centered log solution with compact deterministic initial
density. On the physical interval `σ * [yᵢ-δ,yᵢ+δ]` that density contributes
`exp(-β*bᵢ)`; overlapped contributions add. The `log σ` correction
converts to integration in the landscape spatial coordinates. -/
@[expose] def fullSHEInitialBlockReward {ι : Type*} [Fintype ι]
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) {T : ℝ} (hT : 0<T)
    (δ : ℝ) (y b : ι → ℝ) (ω : NoiseTests → ℝ) : ℝ :=
  let σ := landscapeSHESpatialScale T
  let β := landscapeSHEInverseTemperature T
  (log (∑ i, exp (-β*b i)*
    ∫ x in Icc (σ*(y i-δ)) (σ*(y i+δ)), Z.kernel (fullSHEBlockSourceEndpoint hT x) ω)+
    T/24-log σ)/β

theorem measurable_fullSHEInitialBlockReward {ι : Type*} [Fintype ι]
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    {T : ℝ} (hT : 0<T) (δ : ℝ) (y b : ι → ℝ) : Measurable (fullSHEInitialBlockReward Z hT δ y b) := by
  have hEnd : Continuous (fullSHEBlockSourceEndpoint hT) := by
    unfold fullSHEBlockSourceEndpoint
    fun_prop
  have hK : Measurable (fun p : (NoiseTests → ℝ) × ℝ ↦ Z.kernel (fullSHEBlockSourceEndpoint hT p.2) p.1) :=
    mZ.comp ((hEnd.measurable.comp measurable_snd).prodMk measurable_fst)
  unfold fullSHEInitialBlockReward
  refine ((Finset.measurable_sum _ fun i _ ↦ ?_).log.add_const _).sub_const _ |>.div_const _
  exact (hK.stronglyMeasurable.integral_prod_right').measurable.const_mul _

theorem exists_measurePreserving_fullSHEBlockSource {T : ℝ} (hT : 0<T)
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) :
    ∃ η : (NoiseTests → ℝ) → (NoiseTests → ℝ), MeasurePreserving η whiteNoiseLaw whiteNoiseLaw ∧
      ∀ᵐ ω ∂whiteNoiseLaw, ∀ z,
        Z.kernel (fullSHEBlockSourceEndpoint hT (landscapeSHESpatialScale T*z)) (η ω) =
          Z.kernel (bulkRescaledEndpoints hT 0 (narrowWedgeLandscapeEndpoint z)) ω := by
  let A := reindexWhiteNoise measurePreserving_reflectTime
  let B := reindexWhiteNoise (measurePreserving_shiftTime T)
  have hA := measurePreserving_reindexWhiteNoise measurePreserving_reflectTime
  have hB := measurePreserving_reindexWhiteNoise (measurePreserving_shiftTime T)
  refine ⟨B ∘ A,hB.comp hA,?_⟩
  filter_upwards [Z.ae_reverseTime fullChainKernel_symm,hA.quasiMeasurePreserving.ae (Z.ae_shiftTime T)]
    with ω hRev hShift z
  let e := bulkRescaledEndpoints hT 0 (narrowWedgeLandscapeEndpoint z)
  have he : shiftSHEEndpointTime T (reverseSHEEndpointTime e) =
      fullSHEBlockSourceEndpoint hT (landscapeSHESpatialScale T*z) := by
    apply Subtype.ext
    simp [e,bulkRescaledEndpoints,narrowWedgeLandscapeEndpoint,bulkRescaledPosition,landscapeSHESpatialScale,
      shiftSHEEndpointTime,shiftTime,reverseSHEEndpointTime,reflectTime,fullSHEBlockSourceEndpoint]
    ring
  rw [← he]
  exact (hShift (reverseSHEEndpointTime e)).trans (hRev e)

theorem integral_scaled_block {σ : ℝ} (hσ : 0<σ) (a b : ℝ) (p : ℝ → ℝ) :
    (∫ z in Icc a b, p (σ*z)) = σ⁻¹*(∫ z in Icc (σ*a) (σ*b), p z) := by
  have hPre : (fun z : ℝ ↦ σ*z) ⁻¹' Icc (σ*a) (σ*b) = Icc a b := by
    ext z
    simp only [Set.mem_preimage,Set.mem_Icc,mul_le_mul_iff_of_pos_left hσ]
  calc
    (∫ z in Icc a b, p (σ*z)) = ∫ z, (Icc (σ*a) (σ*b)).indicator p (σ*z) := by
      rw [← integral_indicator measurableSet_Icc,← hPre]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ Set.indicator_comp_right (fun z : ℝ ↦ σ*z))
    _ = _ := by
      rw [Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr hσ),smul_eq_mul,integral_indicator measurableSet_Icc]

theorem interval_integral_exp_pos {a b : ℝ} (hab : a<b) (β : ℝ) (f : C(ℝ,ℝ)) :
    0 < ∫ z in Icc a b, exp (β*f z) := by
  have hm : (volume.restrict (Icc a b)) ≠ (0 : Measure ℝ) := by
    intro h
    have hf := congrArg (fun μ : Measure ℝ ↦ μ.real univ) h
    rw [Measure.real_def,Measure.restrict_apply_univ,← Measure.real_def,Real.volume_real_Icc_of_le hab.le] at hf
    simpa using (sub_pos.mpr hab).ne' hf
  have : NeZero (volume.restrict (Icc a b)) := ⟨hm⟩
  exact integral_exp_pos ((continuous_exp.comp (f.continuous.const_mul β)).continuousOn.integrableOn_compact isCompact_Icc)

/-- Reflection about the midpoint of the physical time slab turns each
integrated source interval into the corresponding terminal interval.
The resulting pushforward is the exact soft test of the terminal
narrow-wedge profile, with the spatial Jacobian removed. -/
theorem map_fullSHEInitialBlockReward_eq_map_terminalBlockLogPartition
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    {T : ℝ} (hT : 0<T) {δ : ℝ} (hδ : 0<δ) (y b : ι → ℝ)
    (X : (NoiseTests → ℝ) → C(ℝ,ℝ)) (mX : Measurable X)
    (hX : ∀ᵐ ω ∂whiteNoiseLaw, ∀ z, X ω z = landscapeSHEHeight Z hT (narrowWedgeLandscapeEndpoint z) ω) :
    whiteNoiseLaw.map (fullSHEInitialBlockReward Z hT δ y b) =
      (whiteNoiseLaw.map X).map (terminalBlockLogPartition (landscapeSHEInverseTemperature T) δ y b) := by
  obtain ⟨η,hη,hS⟩ := exists_measurePreserving_fullSHEBlockSource hT Z
  let σ := landscapeSHESpatialScale T
  let β := landscapeSHEInverseTemperature T
  have hσ : 0<σ := landscapeSHESpatialScale_pos hT
  have hβ : 0<β := landscapeSHEInverseTemperature_pos hT
  rw [← hη.map_eq,Measure.map_map (measurable_fullSHEInitialBlockReward Z mZ hT δ y b) hη.measurable]
  rw [hη.map_eq,Measure.map_map (measurable_terminalBlockLogPartition β δ y b) mX]
  apply Measure.map_congr
  filter_upwards [hX,hS,Z.ae_pos_full] with ω hProfile hSource hp
  let f := X ω
  let P (x : ℝ) := Z.kernel (fullSHEBlockSourceEndpoint hT x) (η ω)
  let A (i : ι) := ∫ z in Icc (y i-δ) (y i+δ), exp (β*f z)
  let Q (i : ι) := ∫ x in Icc (σ*(y i-δ)) (σ*(y i+δ)), P x
  let C := exp (T/24)*σ⁻¹
  have hc : 0<C := mul_pos (exp_pos _) (inv_pos.mpr hσ)
  have hAPos (i : ι) : 0<A i := interval_integral_exp_pos (by linarith : y i-δ<y i+δ) β f
  have hA (i : ι) : A i=C*Q i := by
    unfold A C Q
    rw [mul_assoc,← integral_scaled_block hσ,← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Icc
    intro z _
    change exp (β*f z) = exp (T/24)*P (σ*z)
    rw [show f z = _ from hProfile z,landscapeSHEHeight_exp Z hT _ (hp _)]
    rw [show P (σ*z) = _ from hSource z]
    simp [narrowWedgeLandscapeEndpoint]
  have hE (i : ι) :
      exp (β*(compactLaplaceValue β (y i-δ) (y i+δ) f-b i)) = C*(exp (-β*b i)*Q i) := by
    unfold compactLaplaceValue
    change exp (β*(log (A i)/β-b i)) = _
    rw [mul_sub,mul_div_cancel₀ _ hβ.ne',sub_eq_add_neg,exp_add,exp_log (hAPos i),hA]
    ring_nf
  have hSumPos : 0 < ∑ i, exp (-β*b i)*Q i := by
    refine Finset.sum_pos (fun i _ ↦ mul_pos (exp_pos _) ?_) Finset.univ_nonempty
    have h := hAPos i
    rw [hA] at h
    exact (pos_of_mul_pos_right h hc.le)
  change (log (∑ i, exp (-β*b i)*Q i)+T/24-log σ)/β = terminalBlockLogPartition β δ y b f
  unfold terminalBlockLogPartition finiteTerminalLogPartition
  simp_rw [hE]
  rw [← Finset.mul_sum,log_mul hc.ne' hSumPos.ne']
  unfold C
  rw [log_mul (exp_pos _).ne' (inv_pos.mpr hσ).ne',log_exp,log_inv]
  ring

end HalfSpaceKPZ.Polymer
