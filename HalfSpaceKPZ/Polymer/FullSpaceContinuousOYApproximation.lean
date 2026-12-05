module

public import HalfSpaceKPZ.Polymer.FullSpaceContinuousInitialAdmissible
public import HalfSpaceKPZ.Polymer.OConnellYorCoalescingInterpolation
import HalfSpaceKPZ.Polymer.OConnellYorCoalescingInterpolationLimit
import HalfSpaceKPZ.Polymer.OConnellYorCoalescingLogLimit
import HalfSpaceKPZ.Polymer.OConnellYorGaussianScalarBridge

/-! # Semi-discrete approximation of a scalar compact-profile SHE test -/

noncomputable section
public section

open Filter MeasureTheory Real Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

private theorem measurable_oyInterpolatedCoalescingWickPartition_section
    (m N : ℕ) (T x : ℝ) : Measurable (oyInterpolatedCoalescingWickPartition m N T x) := by
  let u := oyCoalescingTerminalCoordinate m N T x
  have mK (j : ℤ) : Measurable (⇑(oyCoalescingWickPartition m N j.toNat T)) :=
    (Lp.stronglyMeasurable _).measurable
  change Measurable (fun ω ↦ linearInterpolate (fun j : ℤ ↦ oyCoalescingWickPartition m N j.toNat T ω) u)
  unfold linearInterpolate
  exact (mK _).add (measurable_const.mul ((mK _).sub (mK _)))

/-- The integrated semi-discrete first partition with its deterministic
heat normalizer restored. The compact integral is in the scaled
spatial coordinate. -/
@[expose] def oyContinuousTerminalMass (N : ℕ) (T L R : ℝ) (h : C(ℝ,ℝ)) (ω : NoiseTests → ℝ) : ℝ :=
  ∫ z in Icc L R, (exp (landscapeSHEInverseTemperature T*h z)*
    heatKernel T.toNNReal (landscapeSHESpatialScale T*z))*
      oyInterpolatedCoalescingWickPartition 0 N T (landscapeSHESpatialScale T*z) ω

theorem measurable_oyContinuousTerminalMass (N : ℕ) (T L R : ℝ) (h : C(ℝ,ℝ)) :
    Measurable (oyContinuousTerminalMass N T L R h) := by
  let β := landscapeSHEInverseTemperature T
  let σ := landscapeSHESpatialScale T
  let F (z : ℝ) (ω : NoiseTests → ℝ) := (exp (β*h z)*heatKernel T.toNNReal (σ*z))*
    oyInterpolatedCoalescingWickPartition 0 N T (σ*z) ω
  have hC (ω : NoiseTests → ℝ) : Continuous (fun z ↦ F z ω) :=
    (((h.continuous.const_mul β).rexp.mul ((continuous_heatKernel _).comp (continuous_id.const_mul σ))).mul
      ((continuous_oyInterpolatedCoalescingWickPartition 0 N T ω).comp (continuous_id.const_mul σ)))
  have mF (z : ℝ) : Measurable (F z) :=
    (measurable_oyInterpolatedCoalescingWickPartition_section 0 N T (σ*z)).const_mul _
  exact ((measurable_uncurry_of_continuous_of_measurable hC mF).stronglyMeasurable.integral_prod_left'
    (μ := volume.restrict (Icc L R))).measurable

private theorem ae_oyGaussianLimit_zero_mul_heat_eq_kernel
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) {T : ℝ} (hT : 0 < T) (x : ℝ) :
    ∀ᵐ ω ∂whiteNoiseLaw, heatKernel T.toNNReal x*oyGaussianCoalescingWickLimit 0 T (-x) hT ω =
      Z.kernel ⟨((0,0),(x,T)),mem_univ _,mem_univ _,hT⟩ ω := by
  let e : SHEEndpointDomain univ := ⟨((0,0),(x,T)),mem_univ _,mem_univ _,hT⟩
  have hp := heatKernel_pos (Real.toNNReal_pos.mpr hT).ne' x
  rw [oyGaussianCoalescingWickLimit_zero_eq_fullSHE]
  simp only [neg_neg]
  filter_upwards [Lp.coeFn_smul (heatKernel T.toNNReal x)⁻¹ (fullSHEKernel 0 0 T x hT),Z.ae_eq e] with ω hω hZ
  rw [hω,Pi.smul_apply,smul_eq_mul,mul_inv_cancel_left₀ hp.ne']
  exact hZ

/-- At fixed positive duration the common-noise approximation may be
integrated against any compact continuous logarithmic terminal profile. -/
theorem tendstoInMeasure_oyContinuousTerminalMass
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) {T L R : ℝ} (hT : 0 < T) (hLR : L < R) (h : C(ℝ,ℝ)) :
    TendstoInMeasure whiteNoiseLaw (fun N ↦ oyContinuousTerminalMass N T L R h) atTop
      (fun ω ↦ ∫ z in Icc L R, exp (landscapeSHEInverseTemperature T*h z)*
        Z.kernel (bulkRescaledEndpoints hT 0 (narrowWedgeLandscapeEndpoint z)) ω) := by
  let β := landscapeSHEInverseTemperature T
  let σ := landscapeSHESpatialScale T
  let U := Icc L R
  let A := max |σ*L| |σ*R|
  have hσ := landscapeSHESpatialScale_pos hT
  have hA : 0 ≤ A := (abs_nonneg _).trans (le_max_left _ _)
  let D := Icc (-A) A
  let E (z : ℝ) : SHEEndpointDomain univ := ⟨((0,0),(z,T)),mem_univ _,mem_univ _,hT⟩
  have hE : Continuous E := by unfold E; fun_prop
  have hEW (z : ℝ) : E (σ*z) = bulkRescaledEndpoints hT 0 (narrowWedgeLandscapeEndpoint z) := by
    apply Subtype.ext
    simp [E,σ,landscapeSHESpatialScale,bulkRescaledEndpoints,bulkRescaledPosition,narrowWedgeLandscapeEndpoint]
    ring
  have hIn {z : ℝ} (hz : z ∈ U) : σ*z ∈ D := by
    have hL : -(σ*L) ≤ A := (neg_le_abs (σ*L)).trans (le_max_left _ _)
    have hR : σ*R ≤ A := (le_abs_self (σ*R)).trans (le_max_right _ _)
    exact ⟨(show -A ≤ σ*L by linarith).trans (mul_le_mul_of_nonneg_left hz.1 hσ.le),
      (mul_le_mul_of_nonneg_left hz.2 hσ.le).trans hR⟩
  obtain ⟨Y,hY,hHolder,hUnif⟩ := exists_holder_tendsto_uniform_oyInterpolatedCoalescingWickPartition 0 hT hA
  have hEq : ∀ᵐ ω ∂whiteNoiseLaw, ∀ y : D, heatKernel T.toNNReal y.val*Y y ω = Z.kernel (E y.val) ω := by
    apply ae_forall_eq_of_ae_continuous
    · filter_upwards [hHolder] with ω ⟨M,_,hM⟩
      exact ((continuous_heatKernel _).comp continuous_subtypeVal).mul
        (continuous_of_local_holder (div_pos (oyConsecutiveEndpointMomentExponent_pos 1) (by norm_num)) hM)
    · exact Z.ae_continuous_and_holder.mono fun ω hC ↦ hC.1.comp (hE.comp continuous_subtypeVal)
    · intro y
      filter_upwards [hY y,ae_oyGaussianLimit_zero_mul_heat_eq_kernel Z hT y.val] with ω h₁ h₂
      rw [← h₁]
      exact h₂
  let W (z : ℝ) := exp (β*h z)*heatKernel T.toNNReal (σ*z)
  have hW : Continuous W := (h.continuous.const_mul β).rexp.mul ((continuous_heatKernel _).comp (continuous_id.const_mul σ))
  obtain ⟨C,hC⟩ := (isCompact_Icc.image hW.norm).bddAbove
  let M := max 1 C
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  let a := ε/(2*M*(R-L))
  have ha : 0 < a := div_pos hε (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hUnif a ha) (fun _ ↦ zero_le) (fun N ↦ ?_)
  refine measure_mono_ae ?_
  filter_upwards [hEq,Z.ae_continuous_and_holder] with ω hω hCont hBad
  by_contra hGood
  let F (z : ℝ) := W z*oyInterpolatedCoalescingWickPartition 0 N T (σ*z) ω
  let G (z : ℝ) := exp (β*h z)*Z.kernel (E (σ*z)) ω
  have hF : IntegrableOn F U := (hW.mul ((continuous_oyInterpolatedCoalescingWickPartition 0 N T ω).comp
    (continuous_id.const_mul σ))).continuousOn.integrableOn_compact isCompact_Icc
  have hG : IntegrableOn G U := ((h.continuous.const_mul β).rexp.mul
    (hCont.1.comp (hE.comp (continuous_id.const_mul σ)))).continuousOn.integrableOn_compact isCompact_Icc
  have hBad' : ε ≤ ‖∫ z in U, F z-G z‖ := by
    rw [integral_sub hF hG]
    simpa only [oyContinuousTerminalMass,← hEW] using hBad
  have hN : ‖∫ z in U, F z-G z‖ ≤ M*a*(R-L) := by
    rw [← Real.volume_real_Icc_of_le hLR.le]
    apply norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top
    intro z hz
    have hSmall := lt_of_not_ge (fun hn ↦ hGood ⟨⟨σ*z,hIn hz⟩,hn⟩)
    have hFactor : F z-G z = W z*(oyInterpolatedCoalescingWickPartition 0 N T (σ*z) ω-Y ⟨σ*z,hIn hz⟩ ω) := by
      unfold F G W
      rw [← hω ⟨σ*z,hIn hz⟩]
      ring
    rw [hFactor,norm_mul,Real.norm_eq_abs (oyInterpolatedCoalescingWickPartition 0 N T (σ*z) ω-_)]
    exact mul_le_mul ((hC (mem_image_of_mem _ hz)).trans (le_max_right _ _)) hSmall.le (abs_nonneg _) hM.le
  have hCalc : M*a*(R-L) = ε/2 := by
    unfold a
    field_simp [hM.ne',(sub_pos.mpr hLR).ne']
  linarith only [hBad'.trans hN,hCalc,hε]

/-- The scaled log of the semi-discrete integrated terminal mass. -/
@[expose] def oyContinuousTerminalReward (N : ℕ) (T L R : ℝ) (h : C(ℝ,ℝ)) (ω : NoiseTests → ℝ) : ℝ :=
  (log (oyContinuousTerminalMass N T L R h ω)+T/24)/landscapeSHEInverseTemperature T

theorem measurable_oyContinuousTerminalReward (N : ℕ) (T L R : ℝ) (h : C(ℝ,ℝ)) :
    Measurable (oyContinuousTerminalReward N T L R h) :=
  ((measurable_oyContinuousTerminalMass N T L R h).log.add_const _).div_const _

/-- The O’Connell–Yor scalar tests converge in probability at each
fixed duration to a variable with exactly the physical initial-profile
SHE law. -/
theorem exists_tendstoInMeasure_oyContinuousTerminalReward
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    {T L R : ℝ} (hT : 0 < T) (hLR : L < R) (h : C(ℝ,ℝ)) :
    ∃ S : (NoiseTests → ℝ) → ℝ, Measurable S ∧
      whiteNoiseLaw.map S = whiteNoiseLaw.map (fullSHEContinuousInitialReward Z hT L R h) ∧
      TendstoInMeasure whiteNoiseLaw (fun N ↦ oyContinuousTerminalReward N T L R h) atTop S := by
  obtain ⟨F,mF,hF⟩ := exists_measurable_landscapeSHEHeight Z mZ hT
  let e : C(ℝ,SHEEndpointDomain univ) := ⟨narrowWedgeLandscapeEndpoint,by unfold narrowWedgeLandscapeEndpoint; fun_prop⟩
  let X (ω : NoiseTests → ℝ) := (F ω).comp e
  have mX : Measurable X := (ContinuousMap.continuous_precomp e).measurable.comp mF
  have hX : ∀ᵐ ω ∂whiteNoiseLaw, ∀ z, X ω z = landscapeSHEHeight Z hT (narrowWedgeLandscapeEndpoint z) ω :=
    hF.mono fun _ hh z ↦ hh (e z)
  let β := landscapeSHEInverseTemperature T
  let S := terminalProfileLogPartition β L R h ∘ X
  let A (ω : NoiseTests → ℝ) := ∫ z in Icc L R, exp (β*h z)*
    Z.kernel (bulkRescaledEndpoints hT 0 (narrowWedgeLandscapeEndpoint z)) ω
  have hLaw : whiteNoiseLaw.map S = whiteNoiseLaw.map (fullSHEContinuousInitialReward Z hT L R h) := by
    change whiteNoiseLaw.map (terminalProfileLogPartition β L R h ∘ X) = _
    rw [← Measure.map_map (measurable_terminalProfileLogPartition β L R h) mX]
    exact (map_fullSHEContinuousInitialReward_eq_map_terminalProfileLogPartition Z mZ hT hLR h X mX hX).symm
  have hExp : ∀ᵐ ω ∂whiteNoiseLaw, (∫ z in Icc L R, exp (β*(X ω+h) z)) = exp (T/24)*A ω := by
    filter_upwards [hX,Z.ae_pos_full] with ω hω hp
    unfold A
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Icc
    intro z _
    change exp (β*(X ω z+h z)) = exp (T/24)*(exp (β*h z)*Z.kernel
      (bulkRescaledEndpoints hT 0 (narrowWedgeLandscapeEndpoint z)) ω)
    rw [mul_add,exp_add,hω,landscapeSHEHeight_exp Z hT _ (hp _)]
    simp only [narrowWedgeLandscapeEndpoint]
    ring
  have hPos : ∀ᵐ ω ∂whiteNoiseLaw, 0 < A ω := hExp.mono fun ω he ↦ by
    have hz := interval_integral_exp_pos hLR β (X ω+h)
    rw [he] at hz
    exact pos_of_mul_pos_right hz (exp_pos _).le
  have hExact : (fun ω ↦ (log (A ω)+T/24)/β) =ᵐ[whiteNoiseLaw] S := by
    filter_upwards [hExp,hPos] with ω he hp
    change (log (A ω)+T/24)/β = log (∫ z in Icc L R, exp (β*(X ω+h) z))/β
    rw [he,log_mul (exp_pos _).ne' hp.ne',log_exp,add_comm (log (A ω))]
  refine ⟨S,(measurable_terminalProfileLogPartition β L R h).comp mX,hLaw,TendstoInMeasure.congr_right hExact ?_⟩
  have hLog := tendstoInMeasure_log_of_ae_pos (fun N ↦ (measurable_oyContinuousTerminalMass N T L R h).aemeasurable)
    (tendstoInMeasure_oyContinuousTerminalMass Z hT hLR h) hPos
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun N ↦ (measurable_oyContinuousTerminalReward N T L R h).aestronglyMeasurable)).mpr
  intro u hu
  obtain ⟨v,hv,hAE⟩ := (hLog.comp hu.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨v,hv,hAE.mono fun ω hω ↦ ?_⟩
  exact (((continuous_id.add continuous_const).div_const β).continuousAt.tendsto.comp hω)

/-- A simultaneous O’Connell–Yor limit along arbitrarily fine lattice
scales suffices for the exact scalar SHE initial-profile limit. No
fixed-duration discretization rate is required. -/
theorem fullSHEInitialContinuousProfileLimit_of_oyDiagonal
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (T : ℕ → ℝ) (hT : ∀ n, 0 < T n) {L R : ℝ} (hLR : L < R) (h : C(ℝ,ℝ))
    (hOY : ∀ k : ℕ → ℕ, ∃ N : ℕ → ℕ, (∀ n, k n ≤ N n) ∧
      TendstoInDistribution (fun n ↦ oyContinuousTerminalReward (N n) (T n) L R h) atTop
        (terminalProfileMaximum L R h) (fun _ ↦ whiteNoiseLaw)
        (parabolicAiryTopLinePathProbability : Measure C(ℝ,ℝ))) :
    FullSHEInitialContinuousProfileLimit Z T hT L R h := by
  choose S mS hLaw hApprox using fun n ↦ exists_tendstoInMeasure_oyContinuousTerminalReward Z mZ (hT n) hLR h
  let a (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have ha (n : ℕ) : 0 < a n := by unfold a; positivity
  have hA : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hCuts (n : ℕ) : ∃ k : ℕ, ∀ j ≥ k,
      whiteNoiseLaw {ω | a n ≤ dist (oyContinuousTerminalReward j (T n) L R h ω) (S n ω)} ≤ ENNReal.ofReal (a n) := by
    have hQ := tendstoInMeasure_iff_dist.mp (hApprox n) (a n) (ha n)
    exact eventually_atTop.mp (hQ.eventually_le_const (ENNReal.ofReal_pos.mpr (ha n)))
  choose k hk using hCuts
  obtain ⟨N,hN,hD⟩ := hOY k
  have hErr : TendstoInMeasure whiteNoiseLaw
      (S-fun n ↦ oyContinuousTerminalReward (N n) (T n) L R h) atTop 0 := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have hEA : Tendsto (fun n ↦ ENNReal.ofReal (a n)) atTop (𝓝 0) := by
      simpa only [Function.comp_def,ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hA
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hEA (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [hA.eventually_lt_const hε] with n hn
    refine (measure_mono ?_).trans (hk n _ (hN n))
    intro ω hω
    change ε ≤ ‖S n ω-oyContinuousTerminalReward (N n) (T n) L R h ω-0‖ at hω
    rw [sub_zero,← dist_eq_norm_sub,dist_comm] at hω
    exact hn.le.trans hω
  have hS := tendstoInDistribution_of_tendstoInMeasure_sub S (terminalProfileMaximum L R h)
    hD hErr (fun n ↦ (mS n).aemeasurable)
  refine ⟨fun n ↦ (measurable_fullSHEContinuousInitialReward Z mZ (hT n) L R h).aemeasurable,
    hS.aemeasurable_limit,?_⟩
  convert hS.tendsto using 2 with n
  exact ProbabilityMeasure.toMeasure_injective (hLaw n).symm

end HalfSpaceKPZ.Polymer
