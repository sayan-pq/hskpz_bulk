import AggarwalHuang.DysonLocalRadialProductTransfer

/-! # Genuine annular radial products with independent quadratic phase scales -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 1500000

theorem image_dysonRadialPhaseParameter_positive_interval {κ l R : ℝ}
    (hκ : 0 < κ) (hl : 0 < l) (hlR : l ≤ R) :
    dysonRadialPhaseParameter κ '' Ioo l R=Ioo (κ*l^2/2) (κ*R^2/2) := by
  ext q
  constructor
  · rintro ⟨p,hp,rfl⟩
    have hp0 := hl.trans hp.1
    have hR := hl.trans_le hlR
    have hL := mul_lt_mul_of_pos_left ((sq_lt_sq₀ hl.le hp0.le).mpr hp.1) hκ
    have hU := mul_lt_mul_of_pos_left ((sq_lt_sq₀ hp0.le hR.le).mpr hp.2) hκ
    exact ⟨by dsimp only [dysonRadialPhaseParameter];linarith only [hL],
      by dsimp only [dysonRadialPhaseParameter];linarith only [hU]⟩
  · intro hq
    have hq0 : 0 < q := lt_trans (by positivity) hq.1
    let p := Real.sqrt (2*q/κ)
    have hArg : 0 < 2*q/κ := div_pos (mul_pos (by norm_num) hq0) hκ
    have hp : 0 < p := Real.sqrt_pos.mpr hArg
    have hSq : p^2=2*q/κ := Real.sq_sqrt hArg.le
    have hMul : κ*p^2=2*q := by rw [hSq];field_simp
    have hL : l^2 < p^2 := by
      apply (mul_lt_mul_iff_left₀ hκ).mp
      linarith only [hMul,hq.1]
    have hU : p^2 < R^2 := by
      apply (mul_lt_mul_iff_left₀ hκ).mp
      linarith only [hMul,hq.2]
    refine ⟨p,⟨(sq_lt_sq₀ hl.le hp.le).mp hL,
      (sq_lt_sq₀ hp.le (hl.trans_le hlR).le).mp hU⟩,?_⟩
    dsimp only [dysonRadialPhaseParameter]
    rw [hSq]
    field_simp

theorem dyson_positive_annular_radial_product_phase_transfer {m : ℕ}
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
    (f₁ f₂ : Bool) (F : ℂ → ℂ → ℂ) {l₁ R₁ l₂ R₂ : ℝ} (hl₁ : 0 < l₁) (hl₂ : 0 < l₂)
    (hlR₁ : l₁ ≤ R₁) (hlR₂ : l₂ ≤ R₂) :
    let Z₁ := dysonRadialPhaseBranch S₁ hDiff₁.continuous ‖dysonSaddleHessian x u₁ v₁‖
    let Z₂ := dysonRadialPhaseBranch S₂ hDiff₂.continuous ‖dysonSaddleHessian x u₂ v₂‖
    let P := dysonAscentPhaseProductKernel x t u₁ v₁ u₂ v₂ Z₁ Z₂ f₁ f₂ F
    let K := dysonPositiveRadialProductKernel S₁ S₂ f₁ f₂ F
    IntegrableOn P (Ioo (‖dysonSaddleHessian x u₁ v₁‖*l₁^2/2) (‖dysonSaddleHessian x u₁ v₁‖*R₁^2/2) ×ˢ Ioo (‖dysonSaddleHessian x u₂ v₂‖*l₂^2/2) (‖dysonSaddleHessian x u₂ v₂‖*R₂^2/2)) (volume.prod volume) →
      IntegrableOn K (Ioo l₁ R₁ ×ˢ Ioo l₂ R₂) (volume.prod volume) ∧
      (∫ p in Ioo l₁ R₁ ×ˢ Ioo l₂ R₂,K p ∂volume.prod volume)=
        (∫ p in Ioo (‖dysonSaddleHessian x u₁ v₁‖*l₁^2/2) (‖dysonSaddleHessian x u₁ v₁‖*R₁^2/2) ×ˢ Ioo (‖dysonSaddleHessian x u₂ v₂‖*l₂^2/2) (‖dysonSaddleHessian x u₂ v₂‖*R₂^2/2),P p ∂volume.prod volume) ∧
      (∫ p in Ioo l₁ R₁ ×ˢ Ioo l₂ R₂,‖K p‖ ∂volume.prod volume)=
        (∫ p in Ioo (‖dysonSaddleHessian x u₁ v₁‖*l₁^2/2) (‖dysonSaddleHessian x u₁ v₁‖*R₁^2/2) ×ˢ Ioo (‖dysonSaddleHessian x u₂ v₂‖*l₂^2/2) (‖dysonSaddleHessian x u₂ v₂‖*R₂^2/2),‖P p‖ ∂volume.prod volume) := by
  intro Z₁ Z₂ P K hP
  let H₁ := ‖dysonSaddleHessian x u₁ v₁‖
  let H₂ := ‖dysonSaddleHessian x u₂ v₂‖
  have hH₁ : 0 < H₁ := (dysonSaddleHessian_re_pos x u₁ hv₁).trans_le (Complex.re_le_norm _)
  have hH₂ : 0 < H₂ := (dysonSaddleHessian_re_pos x u₂ hv₂).trans_le (Complex.re_le_norm _)
  let L := fun p : ℝ×ℝ => |(H₁*p.1)*(H₂*p.2)| •
    P (dysonRadialPhaseParameter H₁ p.1,dysonRadialPhaseParameter H₂ p.2)
  have hEq : EqOn K L (Ioo l₁ R₁ ×ˢ Ioo l₂ R₂) := by
    intro p hp
    have hQ₁ := dysonRadialPhaseParameter_pos hH₁ (hl₁.trans hp.1.1).ne'
    have hQ₂ := dysonRadialPhaseParameter_pos hH₂ (hl₂.trans hp.2.1).ne'
    have hAt₁ : positiveCurveExtension Z₁ (stieltjesSpectralPoint u₁ v₁) (dysonRadialPhaseParameter H₁ p.1)=S₁ p.1 := by
      rw [positiveCurveExtension_of_pos Z₁ _ hQ₁]
      exact dysonRadialPhaseBranch_at_quadratic S₁ hDiff₁.continuous hH₁ (hl₁.trans hp.1.1)
    have hAt₂ : positiveCurveExtension Z₂ (stieltjesSpectralPoint u₂ v₂) (dysonRadialPhaseParameter H₂ p.2)=S₂ p.2 := by
      rw [positiveCurveExtension_of_pos Z₂ _ hQ₂]
      exact dysonRadialPhaseBranch_at_quadratic S₂ hDiff₂.continuous hH₂ (hl₂.trans hp.2.1)
    have hD₁ := deriv_dyson_positive_radial_ascent_eq_phase_velocity x ht hv₁ hMass₁ S₁ hDiff₁ hUpper₁ hPhase₁ (hl₁.trans hp.1.1)
    have hD₂ := deriv_dyson_positive_radial_ascent_eq_phase_velocity x ht hv₂ hMass₂ S₂ hDiff₂ hUpper₂ hPhase₂ (hl₂.trans hp.2.1)
    dsimp only [K,dysonPositiveRadialProductKernel,L,P,dysonAscentPhaseProductKernel]
    rw [hAt₁,hAt₂,hD₁,hD₂,dysonConjugateIf_real_mul,dysonConjugateIf_real_mul,
      abs_of_pos (mul_pos (mul_pos hH₁ (hl₁.trans hp.1.1)) (mul_pos hH₂ (hl₂.trans hp.2.1))),Complex.real_smul]
    push_cast
    ring
  have hAE : K =ᵐ[(volume.prod volume).restrict (Ioo l₁ R₁ ×ˢ Ioo l₂ R₂)] L :=
    (ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)).mono (fun p hp => hEq hp)
  have hJ : IntegrableOn P (Ioo (H₁*l₁^2/2) (H₁*R₁^2/2) ×ˢ Ioo (H₂*l₂^2/2) (H₂*R₂^2/2)) (volume.prod volume) ↔
      IntegrableOn L (Ioo l₁ R₁ ×ˢ Ioo l₂ R₂) (volume.prod volume) := by
    have h := integrableOn_twoParameter_image_iff (dysonRadialPhaseParameter H₁) (dysonRadialPhaseParameter H₂)
      (fun r => H₁*r) (fun r => H₂*r) measurableSet_Ioo measurableSet_Ioo
      (fun p _ => hasDerivAt_dysonRadialPhaseParameter H₁ p)
      (fun p _ => hasDerivAt_dysonRadialPhaseParameter H₂ p)
      ((injOn_dysonRadialPhaseParameter_signed (R:=R₁) hH₁ true).mono
        (show Ioo l₁ R₁ ⊆ morseSignedOpenInterval R₁ true from fun p hp => ⟨hl₁.trans hp.1,hp.2⟩))
      ((injOn_dysonRadialPhaseParameter_signed (R:=R₂) hH₂ true).mono
        (show Ioo l₂ R₂ ⊆ morseSignedOpenInterval R₂ true from fun p hp => ⟨hl₂.trans hp.1,hp.2⟩)) P
    simpa only [image_dysonRadialPhaseParameter_positive_interval hH₁ hl₁ hlR₁,image_dysonRadialPhaseParameter_positive_interval hH₂ hl₂ hlR₂,
      morseSignedOpenInterval,↓reduceIte,twoParameterMap,Prod.map_def,L] using h
  have hL : IntegrableOn L (Ioo l₁ R₁ ×ˢ Ioo l₂ R₂) (volume.prod volume) := hJ.mp hP
  have hIntegral {𝔼 : Type} [NormedAddCommGroup 𝔼] [NormedSpace ℝ 𝔼] (A : ℝ×ℝ → 𝔼) :
      (∫ p in Ioo (H₁*l₁^2/2) (H₁*R₁^2/2) ×ˢ Ioo (H₂*l₂^2/2) (H₂*R₂^2/2),A p ∂volume.prod volume)=
        ∫ p in Ioo l₁ R₁ ×ˢ Ioo l₂ R₂,|(H₁*p.1)*(H₂*p.2)| •
          A (dysonRadialPhaseParameter H₁ p.1,dysonRadialPhaseParameter H₂ p.2) ∂volume.prod volume := by
    have h := integral_twoParameter_image_eq (dysonRadialPhaseParameter H₁) (dysonRadialPhaseParameter H₂)
      (fun r => H₁*r) (fun r => H₂*r) measurableSet_Ioo measurableSet_Ioo
      (fun p _ => hasDerivAt_dysonRadialPhaseParameter H₁ p)
      (fun p _ => hasDerivAt_dysonRadialPhaseParameter H₂ p)
      ((injOn_dysonRadialPhaseParameter_signed (R:=R₁) hH₁ true).mono
        (show Ioo l₁ R₁ ⊆ morseSignedOpenInterval R₁ true from fun p hp => ⟨hl₁.trans hp.1,hp.2⟩))
      ((injOn_dysonRadialPhaseParameter_signed (R:=R₂) hH₂ true).mono
        (show Ioo l₂ R₂ ⊆ morseSignedOpenInterval R₂ true from fun p hp => ⟨hl₂.trans hp.1,hp.2⟩)) A
    simpa only [image_dysonRadialPhaseParameter_positive_interval hH₁ hl₁ hlR₁,image_dysonRadialPhaseParameter_positive_interval hH₂ hl₂ hlR₂,
      morseSignedOpenInterval,↓reduceIte,twoParameterMap,Prod.map_def] using h
  refine ⟨hL.congr hAE.symm,?_,?_⟩
  · exact (integral_congr_ae hAE).trans (hIntegral P).symm
  · have hNorm := hIntegral (fun p => ‖P p‖)
    have hJac : (∫ p in Ioo l₁ R₁ ×ˢ Ioo l₂ R₂,‖L p‖ ∂volume.prod volume)=
        ∫ p in Ioo (H₁*l₁^2/2) (H₁*R₁^2/2) ×ˢ Ioo (H₂*l₂^2/2) (H₂*R₂^2/2),‖P p‖ ∂volume.prod volume := by
      simpa only [L,norm_smul,Real.norm_eq_abs,abs_abs,smul_eq_mul] using hNorm.symm
    exact (integral_congr_ae (hAE.fun_comp norm)).trans hJac

end
end AggarwalHuang
