import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Joining a vanishing growing core to an integrable vanishing tail -/
namespace AggarwalHuang
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 2000000

theorem moving_core_tail_integral_tendsto_zero
    {α : Type*} {l : Filter α} {μ : Measure ℝ}
    (K : α → ℝ → ℂ) (R : α → ℝ) (g : α → ℝ → ℝ)
    (hKM : ∀ᶠ q in l,AEStronglyMeasurable (K q) μ)
    (hCoreI : ∀ᶠ q in l,Integrable ((Iic (R q)).indicator (K q)) μ)
    (hCore : Tendsto (fun q => ∫ r,‖(Iic (R q)).indicator (K q) r‖ ∂μ) l (𝓝 0))
    (hgI : ∀ᶠ q in l,Integrable (g q) μ)
    (hTailBound : ∀ᶠ q in l,∀ᵐ r ∂μ,‖(Ioi (R q)).indicator (K q) r‖ ≤ g q r)
    (hg : Tendsto (fun q => ∫ r,g q r ∂μ) l (𝓝 0)) :
    (∀ᶠ q in l,Integrable (K q) μ) ∧
    Tendsto (fun q => ∫ r,‖K q r‖ ∂μ) l (𝓝 0) ∧
    Tendsto (fun q => ∫ r,K q r ∂μ) l (𝓝 0) := by
  let core := fun q => (Iic (R q)).indicator (K q)
  let tail := fun q => (Ioi (R q)).indicator (K q)
  have hSplit (q : α) (r : ℝ) : K q r=core q r+tail q r := by
    by_cases hr : r ≤ R q
    · simp only [core,tail,Set.indicator_of_mem (show r ∈ Iic (R q) from hr),
        Set.indicator_of_notMem (show r ∉ Ioi (R q) from not_lt.mpr hr),add_zero]
    · simp only [core,tail,Set.indicator_of_notMem (show r ∉ Iic (R q) from hr),
        Set.indicator_of_mem (show r ∈ Ioi (R q) from lt_of_not_ge hr),zero_add]
  have hNormSplit (q : α) (r : ℝ) : ‖K q r‖=‖core q r‖+‖tail q r‖ := by
    by_cases hr : r ≤ R q
    · simp only [core,tail,Set.indicator_of_mem (show r ∈ Iic (R q) from hr),
        Set.indicator_of_notMem (show r ∉ Ioi (R q) from not_lt.mpr hr),norm_zero,add_zero]
    · simp only [core,tail,Set.indicator_of_notMem (show r ∉ Iic (R q) from hr),
        Set.indicator_of_mem (show r ∈ Ioi (R q) from lt_of_not_ge hr),norm_zero,zero_add]
  have hTailI : ∀ᶠ q in l,Integrable (tail q) μ := by
    filter_upwards [hKM,hgI,hTailBound] with q hM hI hBound
    exact hI.mono' (hM.indicator measurableSet_Ioi) hBound
  have hTail : Tendsto (fun q => ∫ r,‖tail q r‖ ∂μ) l (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun q => integral_nonneg (fun r => norm_nonneg _)) ?_ hg
    filter_upwards [hTailI,hgI,hTailBound] with q hI hG hBound
    exact integral_mono_ae hI.norm hG hBound
  have hI : ∀ᶠ q in l,Integrable (K q) μ := by
    filter_upwards [hCoreI,hTailI] with q hC hT
    have h := hC.add hT
    exact h.congr (ae_of_all _ fun r => (hSplit q r).symm)
  have hMass : Tendsto (fun q => ∫ r,‖K q r‖ ∂μ) l (𝓝 0) := by
    have h := hCore.add hTail
    simp only [add_zero] at h
    apply h.congr'
    filter_upwards [hCoreI,hTailI] with q hC hT
    rw [←integral_add hC.norm hT.norm]
    exact integral_congr_ae (ae_of_all _ fun r => (hNormSplit q r).symm)
  exact ⟨hI,hMass,squeeze_zero_norm'
    (Eventually.of_forall fun q => norm_integral_le_integral_norm (K q)) hMass⟩

end
end AggarwalHuang
