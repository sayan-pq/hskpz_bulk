module

public import HalfSpaceKPZ.Polymer.FullSpaceAtomicLaplaceTests
public import HalfSpaceKPZ.Polymer.GumbelSmoothingConverse
import HalfSpaceKPZ.Polymer.FullSpaceSHEPositiveAssociation

/-! # The exact mixed-dependence input for two distinct terminal atoms -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- The scalar atomic limit implies the corresponding joint Laplace value
at the same threshold vector. -/
theorem tendsto_fullSHEAtomicLaplace_of_terminalReward {k : ℕ}
    (Z : ContinuousSHEVersion fullSHEKernelBound univ)
    (mZ : Measurable (Function.uncurry Z.kernel))
    (T : ℕ → ℝ) (hT : ∀ n, 0 < T n) (hScale : Tendsto T atTop atTop)
    (y b : Fin (k+1) → ℝ) (hy : Function.Injective y)
    (h : TendstoInDistribution (fun n ↦ fullSHEAtomicTerminalReward Z (hT n) y b) atTop
      (fun f : ℝ → ℝ ↦ finiteTerminalMaximum (fun i ↦ f (y i)-b i))
      (fun _ ↦ whiteNoiseLaw) parabolicAiryTopLineProcessLaw) :
    Tendsto (fun n ↦ fullSHEAtomicLaplace Z (hT n) y b) atTop
      (𝓝 (extendedAiryGapFunction y (fun i ↦ b i+(y i)^2))) := by
  let A (n : ℕ) := fullSHEAtomicTerminalReward Z (hT n) y b
  let B (f : ℝ → ℝ) := finiteTerminalMaximum (fun i ↦ f (y i)-b i)
  have hμ (n : ℕ) : IsProbabilityMeasure (whiteNoiseLaw.map (A n)) :=
    (Measure.isProbabilityMeasure_map_iff (h.forall_aemeasurable n)).2 inferInstance
  have hν : IsProbabilityMeasure (parabolicAiryTopLineProcessLaw.map B) :=
    (Measure.isProbabilityMeasure_map_iff h.aemeasurable_limit).2 inferInstance
  let μ (n : ℕ) := (whiteNoiseLaw.map (A n)).toProbabilityMeasure
  let ν := (parabolicAiryTopLineProcessLaw.map B).toProbabilityMeasure
  have hCDF : Continuous (cdf (ν : Measure ℝ) : ℝ → ℝ) := by
    change Continuous (cdf (parabolicAiryTopLineProcessLaw.map B) : ℝ → ℝ)
    rw [show (cdf (parabolicAiryTopLineProcessLaw.map B) : ℝ → ℝ) =
      (fun s ↦ extendedAiryGapFunction y (fun i ↦ b i+s+(y i)^2)) from funext (cdf_map_parabolicAtomMaximum y b hy)]
    exact (continuous_extendedAiryGapFunction y).comp
      (continuous_pi fun i ↦ (continuous_const.add continuous_id).add continuous_const)
  have hSoft := tendsto_gumbelSmoothedCDF_of_probabilityMeasure_tendsto
    (tendsto_landscapeSHEInverseTemperature.comp hScale) hCDF (show Tendsto μ atTop (𝓝 ν) from h.tendsto) 0
  change Tendsto (fun n ↦ gumbelSmoothedCDF (whiteNoiseLaw.map (A n))
    (landscapeSHEInverseTemperature (T n)) 0) atTop
    (𝓝 (cdf (parabolicAiryTopLineProcessLaw.map B) 0)) at hSoft
  simpa only [A,B,gumbelSmoothedCDF_fullSHEAtomicTerminalReward_eq_laplace Z mZ,
    cdf_map_parabolicAtomMaximum y b hy,add_zero] using hSoft

/-- The one-point crossover identity determines each soft terminal
Laplace marginal, with its exact parabolic shift. -/
theorem tendsto_fullSHEAtomicLaplace_singleton
    (Z : ContinuousSHEVersion fullSHEKernelBound univ)
    (mZ : Measurable (Function.uncurry Z.kernel)) (hLaw : FullSHEAiryCrossoverLaw Z)
    (T : ℕ → ℝ) (hT : ∀ n, 0 < T n) (hScale : Tendsto T atTop atTop) (y b : ℝ) :
    Tendsto (fun n ↦ fullSHEAtomicLaplace Z (hT n) (fun _ : Fin 1 ↦ y) (fun _ ↦ b)) atTop
      (𝓝 (cdf gueTracyWidomMeasure (b+y^2))) := by
  have hOne := tendstoInDistribution_fullSHEAtomicTerminalReward_singleton Z mZ hLaw T hT hScale y b
  have hMax (v : ℝ) : finiteTerminalMaximum (fun _ : Fin 1 ↦ v) = v := by
    simp [finiteTerminalMaximum]
  have hSingleton : Function.Injective (fun _ : Fin 1 ↦ y) :=
    fun _ _ _ ↦ Subsingleton.elim _ _
  have hTest := tendsto_fullSHEAtomicLaplace_of_terminalReward Z mZ T hT hScale
    (fun _ : Fin 1 ↦ y) (fun _ ↦ b) hSingleton (by simpa only [hMax] using hOne)
  simpa only [extendedAiryGapFunction_one_eq_cdf] using hTest

/-- At every physical time the centered mixed Laplace contribution is nonnegative. -/
theorem fullSHEAtomicLaplace_two_nonneg_covariance
    (Z : ContinuousSHEVersion fullSHEKernelBound univ)
    (mZ : Measurable (Function.uncurry Z.kernel)) {T : ℝ} (hT : 0 < T)
    (y b : Fin 2 → ℝ) :
    0 ≤ fullSHEAtomicLaplace Z hT y b -
      (∏ i : Fin 2, fullSHEAtomicLaplace Z hT (fun _ : Fin 1 ↦ y i) (fun _ ↦ b i)) := by
  rw [sub_nonneg,Fin.prod_univ_two]
  simp only [fullSHEAtomicLaplace,Fin.sum_univ_two,Fin.sum_univ_one]
  exact fullSHE_twoTerminal_laplace_ge_product Z mZ _ _ (exp_nonneg _) (exp_nonneg _)

/-- After the one-point crossover law the only two-atom Laplace input is
the scaled covariance of the two bounded soft responses. -/
theorem tendsto_fullSHEAtomicLaplace_two_iff_covariance
    (Z : ContinuousSHEVersion fullSHEKernelBound univ)
    (mZ : Measurable (Function.uncurry Z.kernel)) (hLaw : FullSHEAiryCrossoverLaw Z)
    (T : ℕ → ℝ) (hT : ∀ n, 0 < T n) (hScale : Tendsto T atTop atTop) (y b : Fin 2 → ℝ) :
    Tendsto (fun n ↦ fullSHEAtomicLaplace Z (hT n) y b) atTop
      (𝓝 (extendedAiryGapFunction y (fun i ↦ b i+(y i)^2))) ↔
    Tendsto (fun n ↦ fullSHEAtomicLaplace Z (hT n) y b -
      (∏ i : Fin 2, fullSHEAtomicLaplace Z (hT n) (fun _ : Fin 1 ↦ y i) (fun _ ↦ b i))) atTop
        (𝓝 (extendedAiryGapFunction y (fun i ↦ b i+(y i)^2) -
          ∏ i : Fin 2, cdf gueTracyWidomMeasure (b i+(y i)^2))) := by
  have hMarginal (i : Fin 2) := tendsto_fullSHEAtomicLaplace_singleton Z mZ hLaw T hT hScale (y i) (b i)
  have hProd : Tendsto (fun n ↦ ∏ i : Fin 2,
      fullSHEAtomicLaplace Z (hT n) (fun _ : Fin 1 ↦ y i) (fun _ ↦ b i)) atTop
        (𝓝 (∏ i : Fin 2, cdf gueTracyWidomMeasure (b i+(y i)^2))) := by
    simpa only [Fin.prod_univ_two] using (hMarginal 0).mul (hMarginal 1)
  exact ⟨fun h ↦ h.sub hProd,fun h ↦ by simpa only [sub_add_cancel] using h.add hProd⟩

end HalfSpaceKPZ.Polymer
