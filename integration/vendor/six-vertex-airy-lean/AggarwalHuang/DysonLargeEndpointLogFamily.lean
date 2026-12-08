import AggarwalHuang.DysonAscentLargeEndpointLogData

/-! # Measurable outer logarithmic estimates for a family of moving endpoints -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000

theorem dyson_large_endpoint_log_family_majorant
    (P ε : ℝ) (hε : 0 < ε) (V Z : C(Ioi (0:ℝ),ℂ)) (s : ℂ)
    (D : ∀ q : Ioi (0:ℝ),1 ≤ q.val → DysonAscentLargeEndpointLogData P q.val V (Z q)) :
    ∃ c : Ioi (0:ℝ) → ℝ,
      (∀ᶠ q in atTop,q.val/2 ≤ c q ∧ c q ≤ 2*q.val) ∧
      ∀ f : Bool,∀ᶠ q in atTop,∀ᵐ r ∂volume.restrict (Ioi ε),
        ‖Complex.log (dysonConjugateIf f (positiveCurveExtension V s r)-Z q)‖+
          ‖Complex.log (dysonConjugateIf f (positiveCurveExtension V s r)-conj (Z q))‖ ≤
            4*(dysonNearFarLogConstant P+100*q.val+11*r+|Real.log (|r-c q|)|) := by
  classical
  let c := fun q : Ioi (0:ℝ) => if h : 1 ≤ q.val then (D q h).phaseOffset else 1
  have hQ : Tendsto (fun q : Ioi (0:ℝ) => q.val) atTop atTop := tendsto_Ioi_atTop.mp tendsto_id
  refine ⟨c,?_,?_⟩
  · filter_upwards [hQ.eventually_ge_atTop 1] with q hq
    simp only [c,dif_pos hq]
    exact ⟨(D q hq).lower,(D q hq).upper⟩
  · intro f
    filter_upwards [hQ.eventually_ge_atTop 1] with q hq
    have hc : c q=(D q hq).phaseOffset := by simp only [c,dif_pos hq]
    have hNe : ∀ᵐ r : ℝ ∂volume,r ≠ c q := by
      simpa only [Set.mem_singleton_iff] using (Set.countable_singleton (c q)).ae_notMem volume
    filter_upwards [ae_restrict_of_ae hNe,ae_restrict_mem measurableSet_Ioi] with r hr hεr
    have hr0 : 0 < r := hε.trans hεr
    let rS : Ioi (0:ℝ) := ⟨r,hr0⟩
    have hOff : rS.val ≠ (D q hq).phaseOffset := by simpa only [rS,←hc] using hr
    have h0 := (D q hq).bound rS hOff f false
    have h1 := (D q hq).bound rS hOff f true
    simp only [dysonConjugateIf,Bool.false_eq_true,if_false,if_true,rS,←hc] at h0 h1
    rw [positiveCurveExtension_of_pos V s hr0]
    dsimp only [dysonConjugateIf]
    linarith only [h0,h1]

end
end AggarwalHuang
