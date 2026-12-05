module

public import HalfSpaceKPZ.Polymer.FullSpaceNarrowWedgeAtomicTests
public import HalfSpaceKPZ.Polymer.GumbelSmoothing

/-! # One Laplace value per atomic threshold vector suffices -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- A single joint Laplace value for the actual exponential terminal
rewards. The height centering appears inside each coefficient. -/
@[expose] def fullSHEAtomicLaplace {ι : Type*} [Fintype ι]
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) {T : ℝ} (hT : 0 < T)
    (y b : ι → ℝ) : ℝ :=
  ∫ ω, exp (-(∑ i, exp (T/24-landscapeSHEInverseTemperature T*b i) *
    Z.kernel (bulkRescaledEndpoints hT 0 (narrowWedgeLandscapeEndpoint (y i))) ω)) ∂whiteNoiseLaw

/-- A common shift of the thresholds converts the atomic Laplace value
into the scalar Gumbel-smoothed CDF at the shifted threshold. -/
theorem gumbelSmoothedCDF_fullSHEAtomicTerminalReward_eq_laplace {ι : Type*}
    [Fintype ι] [Nonempty ι] (Z : ContinuousSHEVersion fullSHEKernelBound univ)
    (mZ : Measurable (Function.uncurry Z.kernel)) {T : ℝ} (hT : 0 < T)
    (y b : ι → ℝ) (s : ℝ) :
    gumbelSmoothedCDF (whiteNoiseLaw.map (fullSHEAtomicTerminalReward Z hT y b))
        (landscapeSHEInverseTemperature T) s =
      fullSHEAtomicLaplace Z hT y (fun i ↦ b i+s) := by
  let β := landscapeSHEInverseTemperature T
  let K (ω : NoiseTests → ℝ) (i : ι) :=
    Z.kernel (bulkRescaledEndpoints hT 0 (narrowWedgeLandscapeEndpoint (y i))) ω
  let S (ω : NoiseTests → ℝ) := ∑ i, exp (-β*b i)*K ω i
  have hβ : 0 < β := landscapeSHEInverseTemperature_pos hT
  unfold gumbelSmoothedCDF fullSHEAtomicLaplace
  rw [integral_map (measurable_fullSHEAtomicTerminalReward Z mZ hT y b).aemeasurable (by fun_prop)]
  apply integral_congr_ae
  filter_upwards [Z.ae_pos_full] with ω hω
  have hS : 0 < S ω := Finset.sum_pos
    (fun i _ ↦ mul_pos (exp_pos _) (hω _)) Finset.univ_nonempty
  have hForm : β*(fullSHEAtomicTerminalReward Z hT y b ω-s) =
      (T/24-β*s)+log (S ω) := by
    change β*((log (S ω)+T/24)/β-s) = _
    field_simp [hβ.ne']
    ring
  change exp (-exp (β*(fullSHEAtomicTerminalReward Z hT y b ω-s))) =
    exp (-(∑ i, exp (T/24-β*(b i+s))*K ω i))
  rw [hForm,exp_add,exp_log hS]
  congr 2
  unfold S
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_assoc,← exp_add]
  congr 2
  ring

private theorem measurable_parabolicAtomMaximum {k : ℕ} (y b : Fin (k+1) → ℝ) :
    Measurable (fun f : ℝ → ℝ ↦ finiteTerminalMaximum (fun i ↦ f (y i)-b i)) := by
  apply continuous_finiteTerminalMaximum.measurable.comp
  exact Measurable.of_eval fun i ↦ (measurable_pi_apply (y i)).sub_const _

/-- The CDF of a finite shifted Airy maximum is precisely the extended
Airy determinant with shifted parabolic thresholds. -/
theorem cdf_map_parabolicAtomMaximum {k : ℕ} (y b : Fin (k+1) → ℝ)
    (hy : Function.Injective y) (s : ℝ) :
    cdf (parabolicAiryTopLineProcessLaw.map
      (fun f : ℝ → ℝ ↦ finiteTerminalMaximum (fun i ↦ f (y i)-b i))) s =
        extendedAiryGapFunction y (fun i ↦ b i+s+(y i)^2) := by
  let A (f : ℝ → ℝ) := finiteTerminalMaximum (fun i ↦ f (y i)-b i)
  have mA : Measurable A := measurable_parabolicAtomMaximum y b
  have : IsProbabilityMeasure (parabolicAiryTopLineProcessLaw.map A) :=
    (Measure.isProbabilityMeasure_map_iff mA.aemeasurable).2 inferInstance
  change cdf (parabolicAiryTopLineProcessLaw.map A) s = _
  rw [cdf_eq_real,Measure.real,Measure.map_apply mA measurableSet_Iic,← Measure.real]
  have hE : A ⁻¹' Iic s = (fun f : ℝ → ℝ ↦ f ∘ y) ⁻¹' Iic (fun i ↦ b i+s) := by
    ext f
    simp only [A,finiteTerminalMaximum,mem_preimage,mem_Iic,Pi.le_def,Function.comp_apply,Finset.sup'_le_iff,Finset.mem_univ,true_implies]
    exact forall_congr' fun _ ↦ by constructor <;> intro h <;> linarith
  rw [hE,parabolicAiryTopLineProcessLaw_real_eval_Iic y _ hy]

end HalfSpaceKPZ.Polymer
