import AggarwalHuang.DysonPhaseLiftAnalytic
import AggarwalHuang.DysonWeightedVerticalAscentCap
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.MeasureTheory.Topology

/-! # Every fixed height is exceptional only on a null set of actual ascent phases -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 1200000

theorem dyson_ascent_height_not_constant {n : ℕ} (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t)
    (E : ℝ) (offset : ℂ) (W : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t E x (W q)=offset+(q.val:ℂ)) (h : ℝ) :
    ∃ q : Ioi (0:ℝ),(W q).im ≠ h := by
  by_cases hh : 0 < h
  · have hLimit := tendsto_shifted_dyson_ascent_height_zero x ht E offset W hUpper hPhase
    obtain ⟨q,hq⟩ := (hLimit.eventually (Iio_mem_nhds hh)).exists
    exact ⟨q,ne_of_lt hq⟩
  · let q : Ioi (0:ℝ) := ⟨1,by norm_num⟩
    exact ⟨q,ne_of_gt ((not_lt.mp hh).trans_lt (hUpper q))⟩

theorem ae_dyson_ascent_height_ne {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u v : ℝ} (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹)
    (W : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(q.val:ℂ)) (h : ℝ) :
    ∀ᵐ q ∂(volume : Measure ℝ).restrict (Ioi 0),
      (positiveCurveExtension W (stieltjesSpectralPoint u v) q).im ≠ h := by
  let H := fun q => (positiveCurveExtension W (stieltjesSpectralPoint u v) q).im
  have hA : AnalyticOnNhd ℝ H (Ioi 0) := analyticOnNhd_im_finiteDysonPhase_curve x ht hv hMass
    (by norm_num : (1:ℝ) ≠ 0) W hUpper (fun q => by simpa only [one_mul] using hPhase q)
  have hConst : AnalyticOnNhd ℝ (fun _ : ℝ => h) (Ioi 0) := analyticOnNhd_const
  obtain hEq|hDisc := hA.eqOn_or_eventually_ne_of_preconnected hConst isPreconnected_Ioi
  · obtain ⟨q,hq⟩ := dyson_ascent_height_not_constant x ht (dysonGraphEdge t x u v)
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)) W hUpper hPhase h
    apply False.elim
    apply hq
    simpa only [H,positiveCurveExtension_of_pos W (stieltjesSpectralPoint u v) q.property] using hEq q.property
  · exact ae_restrict_le_codiscreteWithin measurableSet_Ioi hDisc

theorem dyson_ascent_height_meromorphic_and_ae_ne_on_positive_interval {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u v l r : ℝ} (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹)
    (W : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(q.val:ℂ))
    (hl : 0 < l) (hlr : l ≤ r) (h : ℝ) :
    let H := fun q => (positiveCurveExtension W (stieltjesSpectralPoint u v) q).im
    MeromorphicOn H (uIcc l r) ∧ ∀ᵐ q ∂(volume : Measure ℝ).restrict (Icc l r),H q ≠ h := by
  intro H
  have hA : AnalyticOnNhd ℝ H (Ioi 0) := analyticOnNhd_im_finiteDysonPhase_curve x ht hv hMass
    (by norm_num : (1:ℝ) ≠ 0) W hUpper (fun q => by simpa only [one_mul] using hPhase q)
  have hSub : uIcc l r ⊆ Ioi (0:ℝ) := by
    rw [uIcc_of_le hlr]
    exact fun q hq => hl.trans_le hq.1
  refine ⟨(hA.mono hSub).meromorphicOn,?_⟩
  exact ae_restrict_of_ae_restrict_of_subset (fun q hq => hl.trans_le hq.1)
    (ae_dyson_ascent_height_ne x ht hv hMass W hUpper hPhase h)

end
end AggarwalHuang
