module

public import HalfSpaceKPZ.Polymer.FullSpaceAtomicEqualRewards

/-! # Zero-height continuous profiles suffice for the two-terminal test -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private theorem penalizedBlockProfile_const_sub {ι : Type*} [Fintype ι] [Nonempty ι]
    (δ M : ℝ) (y : ι → ℝ) (c : ℝ) :
    penalizedBlockProfile δ M y (fun _ ↦ c) =
      penalizedBlockProfile δ M y (fun _ ↦ 0)+ContinuousMap.const ℝ (-c) := by
  ext x
  rw [add_apply,ContinuousMap.const_apply,penalizedBlockProfile_apply,
    penalizedBlockProfile_apply,finiteTerminalMaximum,finiteTerminalMaximum,Finset.sup'_add]
  congr 1
  funext i
  ring

private theorem ae_fullSHEContinuousInitialReward_add_const
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) {T : ℝ} (hT : 0 < T)
    {L R : ℝ} (hLR : L < R) (h : C(ℝ,ℝ)) (c : ℝ) :
    ∀ᵐ ω ∂whiteNoiseLaw,
      fullSHEContinuousInitialReward Z hT L R (h+ContinuousMap.const ℝ c) ω =
        fullSHEContinuousInitialReward Z hT L R h ω+c := by
  filter_upwards [Z.ae_continuous_and_holder,Z.ae_pos_full] with ω hCon hp
  let σ := landscapeSHESpatialScale T
  let β := landscapeSHEInverseTemperature T
  let K (x : ℝ) := Z.kernel (fullSHEBlockSourceEndpoint hT x) ω
  have hEnd : Continuous (fullSHEBlockSourceEndpoint hT) := by
    unfold fullSHEBlockSourceEndpoint
    fun_prop
  have hK : Continuous K := hCon.1.comp hEnd
  have hpK (x : ℝ) : 0 < K x := hp _
  let f : C(ℝ,ℝ) := ⟨fun x ↦ β*h (x/σ)+log (K x),
    ((h.continuous.comp (continuous_id.div_const σ)).const_mul β).add (hK.log fun x ↦ (hpK x).ne')⟩
  let U := Icc (σ*L) (σ*R)
  let A := ∫ x in U, exp (β*h (x/σ))*K x
  have hAP : 0 < A := by
    have hf := interval_integral_exp_pos (mul_lt_mul_of_pos_left hLR (landscapeSHESpatialScale_pos hT)) 1 f
    convert hf using 1
    unfold A
    apply setIntegral_congr_fun measurableSet_Icc
    intro x _
    change exp (β*h (x/σ))*K x = exp (1*(β*h (x/σ)+log (K x)))
    rw [one_mul,exp_add,exp_log (hpK x)]
  have hI : (∫ x in U, exp (β*(h+ContinuousMap.const ℝ c) (x/σ))*K x) = exp (β*c)*A := by
    unfold A
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Icc
    intro x _
    simp only [add_apply,ContinuousMap.const_apply,mul_add,exp_add]
    ring
  change (log (∫ x in U, exp (β*(h+ContinuousMap.const ℝ c) (x/σ))*K x)+T/24-log σ)/β =
    (log A+T/24-log σ)/β+c
  rw [hI,log_mul (exp_pos _).ne' hAP.ne',log_exp]
  have hβ : β ≠ 0 := (landscapeSHEInverseTemperature_pos hT).ne'
  field_simp [hβ]
  ring

private theorem terminalProfileMaximum_add_const {L R : ℝ} (hLR : L ≤ R)
    (h f : C(ℝ,ℝ)) (c : ℝ) : terminalProfileMaximum L R (h+ContinuousMap.const ℝ c) f =
      terminalProfileMaximum L R h f+c := by
  obtain ⟨z,hz,hMax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hLR) (f+h).continuous.continuousOn
  have hGreatest : IsGreatest ((⇑(f+h)) '' Icc L R) ((f+h) z) :=
    ⟨mem_image_of_mem _ hz,by rintro _ ⟨x,hx,rfl⟩; exact hMax hx⟩
  have hGreatest' : IsGreatest ((⇑(f+(h+ContinuousMap.const ℝ c))) '' Icc L R) ((f+h) z+c) := by
    refine ⟨⟨z,hz,by simp only [add_apply,ContinuousMap.const_apply,add_assoc]⟩,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    simpa only [add_apply,ContinuousMap.const_apply,← add_assoc] using add_le_add_left (hMax hx) c
  rw [terminalProfileMaximum,terminalProfileMaximum,hGreatest.csSup_eq,hGreatest'.csSup_eq]

/-- A constant height offset of the initial log profile adds the same
deterministic offset to the physical scalar height and the variational limit. -/
theorem FullSHEInitialContinuousProfileLimit.add_const
    {Z : ContinuousSHEVersion fullSHEKernelBound univ} {T : ℕ → ℝ} {hT : ∀ n, 0 < T n}
    {L R : ℝ} (hLR : L < R) {h : C(ℝ,ℝ)}
    (hLimit : FullSHEInitialContinuousProfileLimit Z T hT L R h) (c : ℝ) :
    FullSHEInitialContinuousProfileLimit Z T hT L R (h+ContinuousMap.const ℝ c) := by
  unfold FullSHEInitialContinuousProfileLimit at hLimit ⊢
  have hShift := TendstoInDistribution.continuous_comp (g := fun x : ℝ ↦ x+c)
    (continuous_id.add continuous_const) hLimit
  refine hShift.congr (fun n ↦ ?_) (ae_of_all _ fun f ↦ (terminalProfileMaximum_add_const hLR.le h f c).symm)
  filter_upwards [ae_fullSHEContinuousInitialReward_add_const Z (hT n) hLR h c] with ω hω
  exact hω.symm

/-- For the arbitrary two-terminal covariance, the required actual SHE
source test need only treat the connected-support profiles with zero on
the two reward intervals and a linear distance penalty in between. -/
theorem tendsto_fullSHEAtomicLaplace_two_covariance_of_zeroRewardPenalizedProfiles
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (hLaw : FullSHEAiryCrossoverLaw Z)
    (T : ℕ → ℝ) (hT : ∀ n, 0 < T n) (hScale : Tendsto T atTop atTop)
    (hProfiles : ∀ (z : Fin 2 → ℝ), z 0 < z 1 → ∀ j k : ℕ,
      FullSHEInitialContinuousProfileLimit Z T hT (z 0-twoBlockRadius z j) (z 1+twoBlockRadius z j)
        (penalizedBlockProfile (twoBlockRadius z j) k z (fun _ ↦ 0)))
    (y b : Fin 2 → ℝ) (hy : y 0 < y 1) :
    Tendsto (fun n ↦ fullSHEAtomicLaplace Z (hT n) y b -
      ∏ i : Fin 2, fullSHEAtomicLaplace Z (hT n) (fun _ : Fin 1 ↦ y i) (fun _ ↦ b i)) atTop
        (𝓝 (extendedAiryGapFunction y (fun i ↦ b i+(y i)^2) -
          ∏ i : Fin 2, cdf gueTracyWidomMeasure (b i+(y i)^2))) := by
  apply tendsto_fullSHEAtomicLaplace_two_covariance_of_equalRewardPenalizedProfiles Z mZ hLaw T hT hScale ?_ y b hy
  intro z c hz j k
  rw [penalizedBlockProfile_const_sub]
  exact (hProfiles z hz j k).add_const (by linarith [twoBlockRadius_pos hz j]) (-c)

end HalfSpaceKPZ.Polymer
