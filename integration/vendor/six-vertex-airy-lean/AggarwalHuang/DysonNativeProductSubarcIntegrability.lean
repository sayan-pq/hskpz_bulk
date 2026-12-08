import AggarwalHuang.DysonNativeNinePieceIntegral

/-! # Actual native path restrictions inherit genuine joint integrability -/
namespace AggarwalHuang
open Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1000000

theorem DysonContourArc.product_integrable_of_subarc_paths
    {a b A B l u L U : ℝ} (γ : DysonContourArc a b) (η : DysonContourArc A B)
    (P : DysonContourArc l u) (Q : DysonContourArc L U)
    (hal : a ≤ l) (hlu : l ≤ u) (hub : u ≤ b)
    (hAL : A ≤ L) (hLU : L ≤ U) (hUB : U ≤ B)
    (hP : EqOn P.path γ.path (Icc l u)) (hQ : EqOn Q.path η.path (Icc L U))
    (K : ℂ → ℂ → ℂ)
    (hI : Integrable (dysonNativeProductKernel γ η K)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc A B)))) :
    Integrable (dysonNativeProductKernel P Q K)
      ((volume.restrict (Ioc l u)).prod (volume.restrict (Ioc L U))) := by
  have hMeasure : (volume.restrict (Ioc l u)).prod (volume.restrict (Ioc L U)) ≤
      (volume.restrict (Ioc a b)).prod (volume.restrict (Ioc A B)) := by
    rw [Measure.prod_restrict,Measure.prod_restrict]
    apply Measure.restrict_mono _ le_rfl
    exact Set.prod_mono (fun q hq => ⟨hal.trans_lt hq.1,hq.2.trans hub⟩)
      (fun q hq => ⟨hAL.trans_lt hq.1,hq.2.trans hUB⟩)
  have hRestricted := hI.mono_measure hMeasure
  have hPEq := γ.ae_path_velocity_eq_of_piece P hal hlu hub hP
  have hQEq := η.ae_path_velocity_eq_of_piece Q hAL hLU hUB hQ
  apply hRestricted.congr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hPEq,
    Measure.quasiMeasurePreserving_snd.ae hQEq] with p hp hq
  simp only [dysonNativeProductKernel,hp.1,hp.2,hq.1,hq.2]

end
end AggarwalHuang
