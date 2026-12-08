import AggarwalHuang.DysonPositiveRadialProductTransfer

/-! # Genuine finite radial products with independent quadratic phase scales -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 1500000

theorem dyson_positive_local_radial_product_phase_transfer {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (S₁ S₂ : ℝ → ℂ) (hDiff₁ : Differentiable ℝ S₁) (hDiff₂ : Differentiable ℝ S₂)
    (hUpper₁ : ∀ r,0 < (S₁ r).im) (hUpper₂ : ∀ r,0 < (S₂ r).im)
    (hPhase₁ : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S₁ r)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+
        ((‖dysonSaddleHessian x u₁ v₁‖*r^2/2:ℝ):ℂ))
    (hPhase₂ : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S₂ r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*r^2/2:ℝ):ℂ))
    (f₁ f₂ : Bool) (F : ℂ → ℂ → ℂ) {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) :
    let Z₁ := dysonRadialPhaseBranch S₁ hDiff₁.continuous ‖dysonSaddleHessian x u₁ v₁‖
    let Z₂ := dysonRadialPhaseBranch S₂ hDiff₂.continuous ‖dysonSaddleHessian x u₂ v₂‖
    let P := dysonAscentPhaseProductKernel x t u₁ v₁ u₂ v₂ Z₁ Z₂ f₁ f₂ F
    let K := dysonPositiveRadialProductKernel S₁ S₂ f₁ f₂ F
    IntegrableOn P (Ioo 0 (‖dysonSaddleHessian x u₁ v₁‖*R₁^2/2) ×ˢ Ioo 0 (‖dysonSaddleHessian x u₂ v₂‖*R₂^2/2)) (volume.prod volume) →
      IntegrableOn K (Ioo 0 R₁ ×ˢ Ioo 0 R₂) (volume.prod volume) ∧
      (∫ p in Ioo 0 R₁ ×ˢ Ioo 0 R₂,K p ∂volume.prod volume)=
        (∫ p in Ioo 0 (‖dysonSaddleHessian x u₁ v₁‖*R₁^2/2) ×ˢ Ioo 0 (‖dysonSaddleHessian x u₂ v₂‖*R₂^2/2),P p ∂volume.prod volume) ∧
      (∫ p in Ioo 0 R₁ ×ˢ Ioo 0 R₂,‖K p‖ ∂volume.prod volume)=
        (∫ p in Ioo 0 (‖dysonSaddleHessian x u₁ v₁‖*R₁^2/2) ×ˢ Ioo 0 (‖dysonSaddleHessian x u₂ v₂‖*R₂^2/2),‖P p‖ ∂volume.prod volume) := by
  intro Z₁ Z₂ P K hP
  let H₁ := ‖dysonSaddleHessian x u₁ v₁‖
  let H₂ := ‖dysonSaddleHessian x u₂ v₂‖
  have hH₁ : 0 < H₁ := (dysonSaddleHessian_re_pos x u₁ hv₁).trans_le (Complex.re_le_norm _)
  have hH₂ : 0 < H₂ := (dysonSaddleHessian_re_pos x u₂ hv₂).trans_le (Complex.re_le_norm _)
  let L := fun p : ℝ×ℝ => |(H₁*p.1)*(H₂*p.2)| •
    P (dysonRadialPhaseParameter H₁ p.1,dysonRadialPhaseParameter H₂ p.2)
  have hEq : EqOn K L (Ioo 0 R₁ ×ˢ Ioo 0 R₂) := by
    intro p hp
    have hQ₁ := dysonRadialPhaseParameter_pos hH₁ hp.1.1.ne'
    have hQ₂ := dysonRadialPhaseParameter_pos hH₂ hp.2.1.ne'
    have hAt₁ : positiveCurveExtension Z₁ (stieltjesSpectralPoint u₁ v₁) (dysonRadialPhaseParameter H₁ p.1)=S₁ p.1 := by
      rw [positiveCurveExtension_of_pos Z₁ _ hQ₁]
      exact dysonRadialPhaseBranch_at_quadratic S₁ hDiff₁.continuous hH₁ hp.1.1
    have hAt₂ : positiveCurveExtension Z₂ (stieltjesSpectralPoint u₂ v₂) (dysonRadialPhaseParameter H₂ p.2)=S₂ p.2 := by
      rw [positiveCurveExtension_of_pos Z₂ _ hQ₂]
      exact dysonRadialPhaseBranch_at_quadratic S₂ hDiff₂.continuous hH₂ hp.2.1
    have hD₁ := deriv_dyson_positive_radial_ascent_eq_phase_velocity x ht hv₁ hMass₁ S₁ hDiff₁ hUpper₁ hPhase₁ hp.1.1
    have hD₂ := deriv_dyson_positive_radial_ascent_eq_phase_velocity x ht hv₂ hMass₂ S₂ hDiff₂ hUpper₂ hPhase₂ hp.2.1
    dsimp only [K,dysonPositiveRadialProductKernel,L,P,dysonAscentPhaseProductKernel]
    rw [hAt₁,hAt₂,hD₁,hD₂,dysonConjugateIf_real_mul,dysonConjugateIf_real_mul,
      abs_of_pos (mul_pos (mul_pos hH₁ hp.1.1) (mul_pos hH₂ hp.2.1)),Complex.real_smul]
    push_cast
    ring
  have hAE : K =ᵐ[(volume.prod volume).restrict (Ioo 0 R₁ ×ˢ Ioo 0 R₂)] L :=
    (ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)).mono (fun p hp => hEq hp)
  have hJ : IntegrableOn P (Ioo 0 (H₁*R₁^2/2) ×ˢ Ioo 0 (H₂*R₂^2/2)) (volume.prod volume) ↔
      IntegrableOn L (Ioo 0 R₁ ×ˢ Ioo 0 R₂) (volume.prod volume) := by
    have h := integrableOn_twoParameter_image_iff (dysonRadialPhaseParameter H₁) (dysonRadialPhaseParameter H₂)
      (fun r => H₁*r) (fun r => H₂*r) measurableSet_Ioo measurableSet_Ioo
      (fun p _ => hasDerivAt_dysonRadialPhaseParameter H₁ p)
      (fun p _ => hasDerivAt_dysonRadialPhaseParameter H₂ p)
      (injOn_dysonRadialPhaseParameter_signed (R:=R₁) hH₁ true)
      (injOn_dysonRadialPhaseParameter_signed (R:=R₂) hH₂ true) P
    simpa only [image_dysonRadialPhaseParameter_positive hH₁ hR₁,image_dysonRadialPhaseParameter_positive hH₂ hR₂,
      morseSignedOpenInterval,↓reduceIte,twoParameterMap,Prod.map_def,L] using h
  have hL : IntegrableOn L (Ioo 0 R₁ ×ˢ Ioo 0 R₂) (volume.prod volume) := hJ.mp hP
  have hIntegral {𝔼 : Type} [NormedAddCommGroup 𝔼] [NormedSpace ℝ 𝔼] (A : ℝ×ℝ → 𝔼) :
      (∫ p in Ioo 0 (H₁*R₁^2/2) ×ˢ Ioo 0 (H₂*R₂^2/2),A p ∂volume.prod volume)=
        ∫ p in Ioo 0 R₁ ×ˢ Ioo 0 R₂,|(H₁*p.1)*(H₂*p.2)| •
          A (dysonRadialPhaseParameter H₁ p.1,dysonRadialPhaseParameter H₂ p.2) ∂volume.prod volume := by
    have h := integral_twoParameter_image_eq (dysonRadialPhaseParameter H₁) (dysonRadialPhaseParameter H₂)
      (fun r => H₁*r) (fun r => H₂*r) measurableSet_Ioo measurableSet_Ioo
      (fun p _ => hasDerivAt_dysonRadialPhaseParameter H₁ p)
      (fun p _ => hasDerivAt_dysonRadialPhaseParameter H₂ p)
      (injOn_dysonRadialPhaseParameter_signed (R:=R₁) hH₁ true)
      (injOn_dysonRadialPhaseParameter_signed (R:=R₂) hH₂ true) A
    simpa only [image_dysonRadialPhaseParameter_positive hH₁ hR₁,image_dysonRadialPhaseParameter_positive hH₂ hR₂,
      morseSignedOpenInterval,↓reduceIte,twoParameterMap,Prod.map_def] using h
  refine ⟨hL.congr hAE.symm,?_,?_⟩
  · exact (integral_congr_ae hAE).trans (hIntegral P).symm
  · have hNorm := hIntegral (fun p => ‖P p‖)
    have hJac : (∫ p in Ioo 0 R₁ ×ˢ Ioo 0 R₂,‖L p‖ ∂volume.prod volume)=
        ∫ p in Ioo 0 (H₁*R₁^2/2) ×ˢ Ioo 0 (H₂*R₂^2/2),‖P p‖ ∂volume.prod volume := by
      simpa only [L,norm_smul,Real.norm_eq_abs,abs_abs,smul_eq_mul] using hNorm.symm
    exact (integral_congr_ae (hAE.fun_comp norm)).trans hJac

end
end AggarwalHuang
