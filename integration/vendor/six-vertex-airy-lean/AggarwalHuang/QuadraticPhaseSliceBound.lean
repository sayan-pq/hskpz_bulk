import AggarwalHuang.QuadraticPhasePairTransfer

namespace AggarwalHuang
open Set MeasureTheory
noncomputable section

theorem quadraticPhase_slice_integrable_integral_norm_le {κ R D : ℝ}
    (hκ : 0 < κ) (hR : 0 < R) (hD : 0 ≤ D) (e : Bool) (F : ℝ → ℂ)
    (hM : AEStronglyMeasurable (fun p => |κ*p| • F (dysonRadialPhaseParameter κ p))
      (volume.restrict (morseSignedOpenInterval R e)))
    (hDom : ∀ p ∈ morseSignedOpenInterval R e,
      ‖|κ*p| • F (dysonRadialPhaseParameter κ p)‖ ≤ D) :
    IntegrableOn F (Ioo 0 (κ*R^2/2)) volume ∧
      (∫ q in Ioo 0 (κ*R^2/2), ‖F q‖) ≤ 2*R*D := by
  have hSub := morseSignedOpenInterval_subset_Icc hR.le e
  have hConst : IntegrableOn (fun _ : ℝ => D) (Icc (-R) R) volume := integrable_const D
  have hCS := hConst.mono_set hSub
  have hAE : ∀ᵐ p : ℝ ∂volume.restrict (morseSignedOpenInterval R e),
      ‖|κ*p| • F (dysonRadialPhaseParameter κ p)‖ ≤ D := (ae_restrict_mem (measurableSet_morseSignedOpenInterval R e)).mono fun p hp => hDom p hp
  have hI : IntegrableOn (fun p => |κ*p| • F (dysonRadialPhaseParameter κ p))
      (morseSignedOpenInterval R e) volume := hCS.mono' hM hAE
  refine ⟨(quadraticPhase_integrableOn_iff hκ hR e F).mpr hI, ?_⟩
  rw [quadraticPhase_integral_eq hκ hR e (fun q => ‖F q‖)]
  have hNorm (p : ℝ) : |κ*p| • ‖F (dysonRadialPhaseParameter κ p)‖ =
      ‖|κ*p| • F (dysonRadialPhaseParameter κ p)‖ := by
    simp only [norm_smul, Real.norm_eq_abs, abs_abs, smul_eq_mul]
  simp_rw [hNorm]
  refine (integral_mono_ae hI.norm hCS hAE).trans ?_
  have hMono := setIntegral_mono_set hConst (ae_of_all _ fun _ => hD) (ae_of_all _ fun _ hmem => hSub hmem)
  refine hMono.trans_eq ?_
  rw [integral_const]
  simp only [MeasurableSet.univ, measureReal_restrict_apply, univ_inter, smul_eq_mul,
    Real.volume_real_Icc_of_le (by linarith only [hR] : -R ≤ R)]
  ring

end
end AggarwalHuang
