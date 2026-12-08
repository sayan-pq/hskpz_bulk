import AggarwalHuang.BoundedKernelSectionContinuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Double substitution for a bounded kernel with one exceptional point

The inner substitution holds whenever the outer image is nonzero.
Injectivity of the outer parameter map makes the remaining parameter
set null.  Continuity of the inner integral then permits the outer
substitution without requiring a continuous kernel value at the origin.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open scoped Interval Topology

noncomputable section

theorem intervalIntegral_comp_smul_on_Icc
    {a b : ℝ} (hab : a ≤ b) {ρ ρ' : ℝ → ℝ} {J : Set ℝ} {g : ℝ → ℂ}
    (hρ : ContinuousOn ρ (Icc a b)) (hρ' : ContinuousOn ρ' (Icc a b))
    (hDerivρ : ∀ q ∈ Icc a b, HasDerivAt ρ (ρ' q) q)
    (hMaps : MapsTo ρ (Icc a b) J) (hg : ContinuousOn g J) :
    (∫ q in a..b, ρ' q • g (ρ q)) = ∫ q in ρ a..ρ b, g q := by
  apply intervalIntegral.integral_comp_smul_deriv''
  · simpa only [uIcc_of_le hab] using hρ
  · simp only [min_eq_left hab,max_eq_right hab]
    exact fun q hq => (hDerivρ q ⟨hq.1.le,hq.2.le⟩).hasDerivWithinAt
  · simpa only [uIcc_of_le hab] using hρ'
  · apply hg.mono
    simpa only [uIcc_of_le hab] using hMaps.image_subset

theorem ae_ne_zero_on_of_injectiveOn_real
    {σ : ℝ → ℝ} {c d : ℝ} (hInj : InjOn σ (Icc c d)) :
    ∀ᵐ r : ℝ ∂volume, r ∈ Icc c d → σ r ≠ 0 := by
  by_cases hRoot : ∃ r ∈ Icc c d, σ r=0
  · obtain ⟨r₀,hr₀,hZero⟩ := hRoot
    have hAE : ∀ᵐ r : ℝ ∂volume, r ≠ r₀ := by
      apply ae_iff.mpr
      simp
    filter_upwards [hAE] with r hr
    intro hrMem hrZero
    exact hr (hInj hrMem hr₀ (hrZero.trans hZero.symm))
  · exact ae_of_all _ fun r hr hZero => hRoot ⟨r,hr,hZero⟩

/-- Exact iterated substitution for a bounded chart kernel continuous
off its shared saddle.  Only the outer parameter map needs injectivity. -/
theorem intervalIntegral_double_comp_smul_of_bounded_off_origin
    {l u a b c d M : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {f : ℝ × ℝ → ℂ}
    (hCont : ContinuousOn f (((Icc l u) ×ˢ (Icc l u)) \ {(0,0)}))
    (hBound : ∀ p ∈ (Icc l u) ×ˢ (Icc l u), ‖f p‖ ≤ M)
    (ρ ρ' σ σ' : ℝ → ℝ)
    (hρ : ContinuousOn ρ (Icc a b)) (hρ' : ContinuousOn ρ' (Icc a b))
    (hDerivρ : ∀ q ∈ Icc a b, HasDerivAt ρ (ρ' q) q)
    (hMapsρ : MapsTo ρ (Icc a b) (Icc l u))
    (hσ : ContinuousOn σ (Icc c d)) (hσ' : ContinuousOn σ' (Icc c d))
    (hDerivσ : ∀ r ∈ Icc c d, HasDerivAt σ (σ' r) r)
    (hMapsσ : MapsTo σ (Icc c d) (Icc l u)) (hInjσ : InjOn σ (Icc c d)) :
    (∫ r in c..d, σ' r • (∫ q in a..b, ρ' q • f (ρ q,σ r))) =
      ∫ r in σ c..σ d, ∫ q in ρ a..ρ b, f (q,r) := by
  have hInner (s : ℝ) (hs : s ∈ Icc l u) (hNonzero : s ≠ 0) :
      (∫ q in a..b, ρ' q • f (ρ q,s)) = ∫ q in ρ a..ρ b, f (q,s) := by
    have hSection : ContinuousOn (fun q : ℝ => f (q,s)) (Icc l u) := by
      apply hCont.comp (continuous_id.prodMk continuous_const).continuousOn
      intro q hq
      refine ⟨⟨hq,hs⟩,?_⟩
      intro hPair
      exact hNonzero (congrArg Prod.snd (mem_singleton_iff.mp hPair))
    exact intervalIntegral_comp_smul_on_Icc hab hρ hρ' hDerivρ hMapsρ hSection
  have hOuterCont : ContinuousOn (fun r : ℝ => ∫ q in ρ a..ρ b, f (q,r)) (Icc l u) :=
    continuousOn_intervalIntegral_of_bounded_off_origin hCont hBound
      (hMapsρ ⟨le_rfl,hab⟩) (hMapsρ ⟨hab,le_rfl⟩)
  have hOuter := intervalIntegral_comp_smul_on_Icc hcd hσ hσ' hDerivσ hMapsσ hOuterCont
  have hCongr : (∫ r in c..d, σ' r • (∫ q in a..b, ρ' q • f (ρ q,σ r))) =
      ∫ r in c..d, σ' r • (∫ q in ρ a..ρ b, f (q,σ r)) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [ae_ne_zero_on_of_injectiveOn_real hInjσ] with r hr
    intro hrInterval
    have hrMem : r ∈ Icc c d := by
      have hMem := uIoc_subset_uIcc hrInterval
      simpa only [uIcc_of_le hcd] using hMem
    rw [hInner (σ r) (hMapsσ hrMem) (hr hrMem)]
  exact hCongr.trans hOuter

end
end AggarwalHuang
