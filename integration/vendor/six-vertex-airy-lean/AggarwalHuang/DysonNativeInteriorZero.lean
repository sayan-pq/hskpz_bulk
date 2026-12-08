import AggarwalHuang.DysonContourArcs

/-! # Interior zero values give genuine native integrability and zero integral -/
namespace AggarwalHuang
open Set MeasureTheory
noncomputable section

theorem DysonContourArc.integrable_integral_zero_of_interior_zero
    {a b : ℝ} (hab : a ≤ b) (U : DysonContourArc a b) (f : ℂ → ℂ)
    (hZero : ∀ q ∈ Ioo a b,f (U.path q)=0) :
    IntervalIntegrable (fun q => U.velocity q*f (U.path q)) volume a b ∧ U.integral f=0 := by
  have hMem : ∀ᵐ q : ℝ ∂volume.restrict (Icc a b),q ∈ Ioo a b := by
    rw [←Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  have hAE : (fun q => U.velocity q*f (U.path q))=ᵐ[volume.restrict (Icc a b)] 0 :=
    hMem.mono fun q hq => by simp only [Pi.zero_apply,hZero q hq,mul_zero]
  have hI : IntegrableOn (fun q => U.velocity q*f (U.path q)) (Icc a b) volume :=
    (integrable_zero ℝ ℂ (volume.restrict (Icc a b))).congr hAE.symm
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hab enorm_ne_top).mpr hI,?_⟩
  unfold DysonContourArc.integral
  rw [intervalIntegral.integral_of_le hab,←integral_Icc_eq_integral_Ioc,integral_congr_ae hAE]
  exact integral_zero _ _

end
end AggarwalHuang
