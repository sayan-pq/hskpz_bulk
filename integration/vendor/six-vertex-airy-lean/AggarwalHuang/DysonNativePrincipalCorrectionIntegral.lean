import AggarwalHuang.DysonContourArcs

/-! # Exact finite principal and correction integrals from an AE slice identity -/
namespace AggarwalHuang
open Set MeasureTheory
noncomputable section

theorem DysonContourArc.integrable_principal_and_integral_eq_of_ae_slice {l u : ℝ}
    (U : DysonContourArc l u) (hlu : l ≤ u) (R P C : ℂ → ℂ)
    (hR : IntervalIntegrable (fun q => U.velocity q*R (U.path q)) volume l u)
    (hC : IntervalIntegrable (fun q => U.velocity q*C (U.path q)) volume l u)
    (hEq : ∀ᵐ q ∂volume.restrict (Ioc l u),R (U.path q)=P (U.path q)+C (U.path q)) :
    IntervalIntegrable (fun q => U.velocity q*P (U.path q)) volume l u ∧
      U.integral R=U.integral P+U.integral C := by
  let μ := (volume : Measure ℝ).restrict (Ioc l u)
  have hRI : Integrable (fun q => U.velocity q*R (U.path q)) μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hlu).mp hR
  have hCI : Integrable (fun q => U.velocity q*C (U.path q)) μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hlu).mp hC
  have hWeighted : (fun q => U.velocity q*R (U.path q)-U.velocity q*C (U.path q))=ᵐ[μ]
      (fun q => U.velocity q*P (U.path q)) := by
    filter_upwards [hEq] with q hq
    rw [hq]
    ring
  have hPI : Integrable (fun q => U.velocity q*P (U.path q)) μ := (hRI.sub hCI).congr hWeighted
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hlu).mpr hPI,?_⟩
  unfold DysonContourArc.integral
  simp_rw [intervalIntegral.integral_of_le hlu]
  change (∫ q,U.velocity q*R (U.path q) ∂μ)=
    (∫ q,U.velocity q*P (U.path q) ∂μ)+(∫ q,U.velocity q*C (U.path q) ∂μ)
  rw [←integral_add hPI hCI]
  apply integral_congr_ae
  filter_upwards [hEq] with q hq
  rw [hq]
  ring


theorem DysonContourArc.intervalIntegrable_reverse_outer_of_product_integrable
    {a b c d : ℝ} (U : DysonContourArc a b) (V : DysonContourArc c d)
    (hab : a ≤ b) (hcd : c ≤ d) (K : ℂ → ℂ → ℂ)
    (hI : Integrable (fun p : ℝ×ℝ => U.velocity p.1*V.velocity p.2*K (U.path p.1) (V.path p.2))
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d)))) :
    IntervalIntegrable (fun r => V.velocity r*U.integral (fun z => K z (V.path r))) volume c d := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hcd).mpr
  apply hI.integral_prod_right.congr
  exact ae_of_all _ fun r => by
    unfold DysonContourArc.integral
    change (∫ q in Ioc a b,U.velocity q*V.velocity r*K (U.path q) (V.path r))=
      V.velocity r*(∫ q in a..b,U.velocity q*K (U.path q) (V.path r))
    rw [intervalIntegral.integral_of_le hab,←integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun q => by ring

end
end AggarwalHuang
