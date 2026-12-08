import AggarwalHuang.SmallSupportDysonSeparatedDepthBound
import AggarwalHuang.ReciprocalMinDepthRectangle
import AggarwalHuang.DeformedDysonVarianceWindow

/-!
# The entire separated sector of the actual Dyson variance integral

The circular-contour bound and the actual two-edge height geometry
control every separated pair in the truncated support. Integrating the
reciprocal minimum depths gives a logarithmic-square bound.
-/

namespace AggarwalHuang

open Set MeasureTheory

noncomputable section

set_option maxHeartbeats 600000 in
/-- Actual finite-Dyson kernel products have a uniform integral bound
on every measurable separated region inside the truncated support. -/
theorem exists_smallSupport_dysonKernel_separatedRegion_integral_bound {m : ℕ}
    (x : Fin (m+1) → ℝ) (hx : ∀ i,|x i| ≤ (1/100:ℝ)) (hxStrict : StrictMono x) :
    ∃ El Er : ℝ,El ∈ Icc (-3:ℝ) 3 ∧ Er ∈ Icc (-3:ℝ) 3 ∧ El < Er ∧ Er-El ≤ 6 ∧
      ∀ δ d : ℝ,0 < δ → 2*δ ≤ Er-El → 0 < d →
      ∀ R : Set (ℝ×ℝ),MeasurableSet R →
      R ⊆ Ioc (El+δ) (Er-δ) ×ˢ Ioc (El+δ) (Er-δ) →
      (∀ p ∈ R,d ≤ |p.2-p.1|) →
      let K (p : ℝ×ℝ) := dysonDeformedKernel (criticalCount m)⁻¹ x p.1 p.2*
        dysonDeformedKernel (criticalCount m)⁻¹ x p.2 p.1
      IntegrableOn K R ((volume : Measure ℝ).prod volume) ∧
        |∫ p in R,K p ∂((volume : Measure ℝ).prod volume)| ≤
          3600*(separatedDysonKernelConstant d)^2*Real.log (6/δ)^2 := by
  obtain ⟨El,Er,hEl,hEr,hOrder,hWidth,hBound⟩ :=
    exists_smallSupport_dysonKernel_globalSeparatedDepth_bound x hx hxStrict
  refine ⟨El,Er,hEl,hEr,hOrder,hWidth,?_⟩
  intro δ d hδ hCut hd R hR hSub hGap K
  have hKC : Continuous K := by
    have h := continuous_dysonDeformedKernel_pair (criticalCount m)⁻¹ x
    have hSwap := h.comp (continuous_swap : Continuous (Prod.swap : ℝ × ℝ → ℝ × ℝ))
    exact h.mul hSwap
  have hI : IntegrableOn K R ((volume : Measure ℝ).prod volume) :=
    (hKC.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (hSub.trans (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))
  have hPoint (p : ℝ×ℝ) (hp : p ∈ R) :
      ‖K p‖ ≤ (900*(separatedDysonKernelConstant d)^2)/
        (min (p.1-El) (Er-p.1)*min (p.2-El) (Er-p.2)) := by
    have hSquare := hSub hp
    have hFirst : p.1 ∈ Ioo El Er :=
      ⟨by linarith only [hSquare.1.1,hδ],by linarith only [hSquare.1.2,hδ]⟩
    have hSecond : p.2 ∈ Ioo El Er :=
      ⟨by linarith only [hSquare.2.1,hδ],by linarith only [hSquare.2.2,hδ]⟩
    simpa only [K,Real.norm_eq_abs] using hBound d hd p.1 hFirst p.2 hSecond (hGap p hp)
  have hIntegral := norm_integral_on_subset_reciprocalMinDepthRectangle_le_width_six
    K hδ hCut hWidth (by positivity) hR hSub hPoint
  refine ⟨hI,?_⟩
  simpa only [Real.norm_eq_abs,show (4:ℝ)*(900*(separatedDysonKernelConstant d)^2)=
    3600*(separatedDysonKernelConstant d)^2 by ring] using hIntegral

/-- In particular the whole off-diagonal sector, including all bulk
and opposite-edge pairs, obeys the same cutoff estimate. -/
theorem exists_smallSupport_dysonKernel_globalSeparated_integral_bound {m : ℕ}
    (x : Fin (m+1) → ℝ) (hx : ∀ i,|x i| ≤ (1/100:ℝ)) (hxStrict : StrictMono x) :
    ∃ El Er : ℝ,El ∈ Icc (-3:ℝ) 3 ∧ Er ∈ Icc (-3:ℝ) 3 ∧ El < Er ∧ Er-El ≤ 6 ∧
      ∀ δ d : ℝ,0 < δ → 2*δ ≤ Er-El → 0 < d →
      let R := {p : ℝ×ℝ | p ∈ Ioc (El+δ) (Er-δ) ×ˢ Ioc (El+δ) (Er-δ) ∧ d ≤ |p.2-p.1|}
      let K (p : ℝ×ℝ) := dysonDeformedKernel (criticalCount m)⁻¹ x p.1 p.2*
        dysonDeformedKernel (criticalCount m)⁻¹ x p.2 p.1
      IntegrableOn K R ((volume : Measure ℝ).prod volume) ∧
        |∫ p in R,K p ∂((volume : Measure ℝ).prod volume)| ≤
          3600*(separatedDysonKernelConstant d)^2*Real.log (6/δ)^2 := by
  obtain ⟨El,Er,hEl,hEr,hOrder,hWidth,hBound⟩ :=
    exists_smallSupport_dysonKernel_separatedRegion_integral_bound x hx hxStrict
  refine ⟨El,Er,hEl,hEr,hOrder,hWidth,?_⟩
  intro δ d hδ hCut hd R K
  have hR : MeasurableSet R :=
    (measurableSet_Ioc.prod measurableSet_Ioc).inter
      (measurableSet_le measurable_const (measurable_snd.sub measurable_fst).abs)
  exact hBound δ d hδ hCut hd R hR (fun _ hp => hp.1) (fun _ hp => hp.2)

end
end AggarwalHuang
