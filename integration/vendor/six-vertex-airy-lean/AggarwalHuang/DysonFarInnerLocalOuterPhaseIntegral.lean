import AggarwalHuang.DysonFarInnerLocalOuterIntegral
import AggarwalHuang.DysonOriginalGraphResiduePhaseCore
import AggarwalHuang.QuadraticPhaseTripleTransfer

/-! # The original far-inner/local-outer graph–residue bound in true phase coordinates -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 2600000

section
variable {𝔼 : Type*} [NormedAddCommGroup 𝔼] [NormedSpace ℝ 𝔼]

theorem quadraticPhase_last_pair_image_integrable_norm_le {κ R ρ B : ℝ} {S : Set ℝ}
    (hS : MeasurableSet S) (hκ : 0 < κ) (hR : 0 < R) (hRρ : R ≤ ρ) (e₂ e₃ : Bool)
    (F K : ThreeParameterPoint → 𝔼)
    (hK : IntegrableOn K (S ×ˢ (Icc (-ρ) ρ ×ˢ Icc (-ρ) ρ)) threeParameterVolume)
    (hB : (∫ p in S ×ˢ (Icc (-ρ) ρ ×ˢ Icc (-ρ) ρ),‖K p‖ ∂threeParameterVolume) ≤ B)
    (hM : AEStronglyMeasurable (fun p : ThreeParameterPoint =>
      |(κ*p.2.1)*(κ*p.2.2)| • F (threeParameterMap id (dysonRadialPhaseParameter κ)
        (dysonRadialPhaseParameter κ) p))
      (threeParameterVolume.restrict (S ×ˢ (morseSignedOpenInterval R e₂ ×ˢ morseSignedOpenInterval R e₃))))
    (hDom : ∀ p ∈ S ×ˢ (morseSignedOpenInterval R e₂ ×ˢ morseSignedOpenInterval R e₃),
      ‖|(κ*p.2.1)*(κ*p.2.2)| • F (threeParameterMap id (dysonRadialPhaseParameter κ)
        (dysonRadialPhaseParameter κ) p)‖ ≤ ‖K p‖) :
    IntegrableOn F (S ×ˢ (Ioo 0 (κ*R^2/2) ×ˢ Ioo 0 (κ*R^2/2))) threeParameterVolume ∧
      (∫ p in S ×ˢ (Ioo 0 (κ*R^2/2) ×ˢ Ioo 0 (κ*R^2/2)),‖F p‖ ∂threeParameterVolume) ≤ B := by
  let T := S ×ˢ (morseSignedOpenInterval R e₂ ×ˢ morseSignedOpenInterval R e₃)
  have hSub (e : Bool) : morseSignedOpenInterval R e ⊆ Icc (-ρ) ρ := by
    intro p hp
    have h := morseSignedOpenInterval_subset_Icc hR.le e hp
    exact ⟨by linarith only [h.1,hRρ],by linarith only [h.2,hRρ]⟩
  have hSubset : T ⊆ S ×ˢ (Icc (-ρ) ρ ×ˢ Icc (-ρ) ρ) :=
    Set.prod_mono Subset.rfl (Set.prod_mono (hSub e₂) (hSub e₃))
  have hIB : (∫ p in T,‖K p‖ ∂threeParameterVolume) ≤ B :=
    (setIntegral_mono_set hK.norm (ae_of_all _ fun p => norm_nonneg (K p)) (ae_of_all _ fun _ hmem => hSubset hmem)).trans hB
  have h := threeParameter_image_integrable_norm_le_of_dom id (dysonRadialPhaseParameter κ) (dysonRadialPhaseParameter κ)
    (fun _ => 1) (fun p => κ*p) (fun p => κ*p) hS
    (measurableSet_morseSignedOpenInterval R e₂) (measurableSet_morseSignedOpenInterval R e₃)
    (fun p _ => hasDerivAt_id p) (fun p _ => hasDerivAt_dysonRadialPhaseParameter κ p)
    (fun p _ => hasDerivAt_dysonRadialPhaseParameter κ p) (injOn_id S)
    (injOn_dysonRadialPhaseParameter_signed hκ e₂) (injOn_dysonRadialPhaseParameter_signed hκ e₃)
    F K (hK.mono_set hSubset) hIB
    (by simpa only [one_mul] using hM) (by simpa only [one_mul] using hDom)
  simpa only [Set.image_id,image_dysonRadialPhaseParameter_signed hκ hR] using h

end

theorem measurable_dysonSignedOriginalGraphResiduePhaseKernel {n : ℕ}
    (x : Fin n → ℝ) (G : VerticalGraph) (t a b cL : ℝ)
    (W Z₁ Z₂ : C(Ioi (0:ℝ),ℂ)) (sₐ sᵦ : ℂ) (eW f₁ f₂ : Bool) :
    Measurable (dysonSignedOriginalGraphResiduePhaseKernel x G t a b cL W Z₁ Z₂ sₐ sᵦ eW f₁ f₂) := by
  have hW := measurable_positiveComplexCurveExtension W sₐ
  have hZ₁ := measurable_positiveComplexCurveExtension Z₁ sᵦ
  have hZ₂ := measurable_positiveComplexCurveExtension Z₂ sₐ
  have hDa := measurable_deriv (finiteDysonPhase t a x)
  have hDb := measurable_deriv (finiteDysonPhase t b x)
  have hPoint := (measurable_dysonSignedOriginalGraphResiduePointKernel x G t a b cL eW f₁ f₂).comp
    ((hW.comp measurable_fst).prodMk ((hZ₁.comp measurable_snd.fst).prodMk (hZ₂.comp measurable_snd.snd)))
  unfold dysonSignedOriginalGraphResiduePhaseKernel
  exact ((((continuous_dysonConjugateIf eW).measurable.comp
      (hDa.comp (hW.comp measurable_fst)).inv.neg).mul
    ((continuous_dysonConjugateIf f₁).measurable.comp (hDb.comp (hZ₁.comp measurable_snd.fst)).inv)).mul
      ((continuous_dysonConjugateIf f₂).measurable.comp (hDa.comp (hZ₂.comp measurable_snd.snd)).inv)).mul hPoint

theorem norm_signed_original_graph_residue_last_pair_quadratic_pullback_eq {n : ℕ}
    (x : Fin n → ℝ) (G : VerticalGraph) (t a b cL κ : ℝ) (hκ : 0 < κ)
    (W Z₁ Z₂ : C(Ioi (0:ℝ),ℂ)) (sₐ sᵦ : ℂ)
    (G₁ G₂ : OpenPartialHomeomorph ℂ ℂ) (d e : ℂ) (eW f₁ f₂ : Bool) (p : ThreeParameterPoint)
    (hZ₁ : positiveCurveExtension Z₁ sᵦ (dysonRadialPhaseParameter κ p.2.1)=dysonMorseRay G₁ (I*d) p.2.1)
    (hZ₂ : positiveCurveExtension Z₂ sₐ (dysonRadialPhaseParameter κ p.2.2)=dysonMorseRay G₂ (I*e) p.2.2)
    (hV₁ : ‖deriv (dysonMorseRay G₁ (I*d)) p.2.1‖=κ*|p.2.1| *
      ‖(deriv (finiteDysonPhase t b x) (dysonMorseRay G₁ (I*d) p.2.1))⁻¹‖)
    (hV₂ : ‖deriv (dysonMorseRay G₂ (I*e)) p.2.2‖=κ*|p.2.2| *
      ‖(deriv (finiteDysonPhase t a x) (dysonMorseRay G₂ (I*e) p.2.2))⁻¹‖) :
    ‖|(κ*p.2.1)*(κ*p.2.2)| •
      dysonSignedOriginalGraphResiduePhaseKernel x G t a b cL W Z₁ Z₂ sₐ sᵦ eW f₁ f₂
        (threeParameterMap id (dysonRadialPhaseParameter κ) (dysonRadialPhaseParameter κ) p)‖=
      ‖dysonFarInnerLocalOuterKernel x G t a b cL (positiveCurveExtension W sₐ) G₁ G₂ d e eW f₁ f₂ p‖ := by
  simp only [dysonSignedOriginalGraphResiduePhaseKernel,threeParameterMap,Prod.map_fst,Prod.map_snd,id_eq,norm_smul,
    Real.norm_eq_abs,abs_abs,norm_mul,norm_neg,norm_dysonConjugateIf,hZ₁,hZ₂,
    dysonFarInnerLocalOuterKernel,hV₁,hV₂,abs_mul,abs_of_pos hκ]
  ring

theorem dyson_far_inner_local_outer_phase_integrable_integral_le_log_three {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ A P cL : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (ha : |dysonGraphEdge t x u₂ v₂| ≤ P) (hb : |dysonGraphEdge t x u₁ v₁| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
    (F : DysonLocalFarMorseFrame x t u₁ v₁ u₂ v₂ P) (G : VerticalGraph)
    (hEven : ∀ y,(G.path (-y)).re=(G.path y).re) (hLine : cL < -(3*P))
    (hGraph : ∀ y,0 < y →
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (G.path y)).im=
        (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im ∧
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (G.path y)).re ≤
        (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).re)
    (W : C(Ioi (0:ℝ),ℂ)) (hWU : ∀ q,0 < (W q).im)
    (hWP : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)-(q.val:ℂ))
    (Z₁ Z₂ : C(Ioi (0:ℝ),ℂ)) (hZ₁U : ∀ q,0 < (Z₁ q).im) (hZ₂U : ∀ q,0 < (Z₂ q).im)
    (hZ₁P : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (Z₁ q)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+(q.val:ℂ))
    (hZ₂P : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z₂ q)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(q.val:ℂ))
    (eW f₁ f₂ : Bool) :
    let K := dysonSignedOriginalGraphResiduePhaseKernel x G t (dysonGraphEdge t x u₂ v₂)
      (dysonGraphEdge t x u₁ v₁) cL W Z₁ Z₂ (stieltjesSpectralPoint u₂ v₂) (stieltjesSpectralPoint u₁ v₁) eW f₁ f₂
    let Q := 100*(P^2)⁻¹
    IntegrableOn K (Ioi Q ×ˢ (Ioo 0 Q ×ˢ Ioo 0 Q)) threeParameterVolume ∧
      (∫ p in Ioi Q ×ˢ (Ioo 0 Q ×ˢ Ioo 0 Q),‖K p‖ ∂threeParameterVolume) ≤
        1000000000000000000000*(Real.log P)^3 := by
  intro K Q
  let κ := F.coefficient
  let R := 10*F.radius
  let L := dysonFarInnerLocalOuterKernel x G t (dysonGraphEdge t x u₂ v₂)
    (dysonGraphEdge t x u₁ v₁) cL (positiveCurveExtension W (stieltjesSpectralPoint u₂ v₂))
    F.leftChart F.rightChart F.leftDirection F.rightDirection eW f₁ f₂
  have hκ : 0 < κ := F.coefficient_pos
  have hR : 0 < R := mul_pos (by norm_num) F.radius_pos
  have hQ : 0 < Q := by
    dsimp only [Q]
    have hP0 : 0 < P := by linarith only [hP]
    positivity
  have hRQ : κ*R^2/2=Q := by dsimp only [κ,R,Q];nlinarith only [F.scale]
  have hB₁ := hBand₁.trans_lt (by norm_num : (1/4:ℝ) < 1/2)
  have hB₂ := hBand₂.trans_lt (by norm_num : (1/4:ℝ) < 1/2)
  have hdU : ‖F.leftDirection‖ ≤ (8/7:ℝ) := by rw [F.left_unit];norm_num
  have hIdU : ‖I*F.leftDirection‖ ≤ (8/7:ℝ) := by simpa only [norm_mul,norm_I,one_mul] using hdU
  have hIeU : ‖I*F.rightDirection‖ ≤ (8/7:ℝ) := by simpa only [norm_mul,norm_I,one_mul] using F.right_norm
  have hAsc₁ : dysonSaddleHessian x u₁ v₁*(I*F.leftDirection)^2=(((1:ℝ)*κ:ℝ):ℂ) := by
    have h := F.left_hessian
    dsimp only [κ]
    rw [mul_pow,I_sq]
    push_cast at h ⊢
    linear_combination -h
  have hAsc₂ : dysonSaddleHessian x u₂ v₂*(I*F.rightDirection)^2=(((1:ℝ)*κ:ℝ):ℂ) := by
    have h := F.right_hessian
    dsimp only [κ]
    rw [mul_pow,I_sq]
    push_cast at h ⊢
    linear_combination -h
  obtain ⟨ε₁,hε₁,hRay₁⟩ := exists_dyson_band_phase_branch_quadratic_parameter x ht hv₁ hMass₁ k₁ hB₁
    (Or.inl rfl) F.left_map F.left_source F.left_target hκ hAsc₁ hIdU hR.le F.local_left hQ hRQ.ge Z₁ hZ₁U
    (by intro q;simpa only [Complex.ofReal_one,mul_one] using hZ₁P q)
  obtain ⟨ε₂,hε₂,hRay₂⟩ := exists_dyson_band_phase_branch_quadratic_parameter x ht hv₂ hMass₂ k₂ hB₂
    (Or.inl rfl) F.right_map F.right_source F.right_target hκ hAsc₂ hIeU hR.le F.local_right hQ hRQ.ge Z₂ hZ₂U
    (by intro q;simpa only [Complex.ofReal_one,mul_one] using hZ₂P q)
  obtain ⟨s₁,hBind₁⟩ := exists_signed_interval_quadratic_ray hκ hR Z₁ (stieltjesSpectralPoint u₁ v₁)
    F.leftChart (I*F.leftDirection) hε₁ (by intro p hp hSmall;exact hRay₁ p hp (hSmall.trans_eq hRQ))
  obtain ⟨s₂,hBind₂⟩ := exists_signed_interval_quadratic_ray hκ hR Z₂ (stieltjesSpectralPoint u₂ v₂)
    F.rightChart (I*F.rightDirection) hε₂ (by intro p hp hSmall;exact hRay₂ p hp (hSmall.trans_eq hRQ))
  obtain ⟨hPhysical,hPhysicalB⟩ := dyson_far_inner_local_outer_integrable_integral_le_log_three x ht hv₁ hv₂
    hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift F G hEven hLine hGraph W hWU hWP eW f₁ f₂
  have hLI : IntegrableOn L (Ioi Q ×ˢ (Icc (-R) R ×ˢ Icc (-R) R)) threeParameterVolume := hPhysical
  have hLB : (∫ p in Ioi Q ×ˢ (Icc (-R) R ×ˢ Icc (-R) R),‖L p‖ ∂threeParameterVolume) ≤
      1000000000000000000000*(Real.log P)^3 := hPhysicalB
  have hKM : Measurable K := measurable_dysonSignedOriginalGraphResiduePhaseKernel x G t _ _ cL W Z₁ Z₂ _ _ eW f₁ f₂
  have hMapM : Measurable (threeParameterMap id (dysonRadialPhaseParameter κ) (dysonRadialPhaseParameter κ)) := by
    unfold threeParameterMap dysonRadialPhaseParameter;fun_prop
  have hJacM : Measurable (fun p : ThreeParameterPoint => |(κ*p.2.1)*(κ*p.2.2)|) := by fun_prop
  have hPullM : AEStronglyMeasurable (fun p : ThreeParameterPoint => |(κ*p.2.1)*(κ*p.2.2)| •
      K (threeParameterMap id (dysonRadialPhaseParameter κ) (dysonRadialPhaseParameter κ) p))
      (threeParameterVolume.restrict (Ioi Q ×ˢ (morseSignedOpenInterval R s₁ ×ˢ morseSignedOpenInterval R s₂))) :=
    (hJacM.smul (hKM.comp hMapM)).aestronglyMeasurable
  have hDom (p : ThreeParameterPoint) (hp : p ∈ Ioi Q ×ˢ
      (morseSignedOpenInterval R s₁ ×ˢ morseSignedOpenInterval R s₂)) :
      ‖|(κ*p.2.1)*(κ*p.2.2)| • K
        (threeParameterMap id (dysonRadialPhaseParameter κ) (dysonRadialPhaseParameter κ) p)‖ ≤ ‖L p‖ := by
    have hp₁ := morseSignedOpenInterval_subset_Icc hR.le s₁ hp.2.1
    have hp₂ := morseSignedOpenInterval_subset_Icc hR.le s₂ hp.2.2
    have hN (s : Bool) (z : ℝ) (hz : z ∈ morseSignedOpenInterval R s) : z ≠ 0 := by
      cases s
      · exact hz.2.ne
      · exact hz.1.ne'
    have hV₁ := norm_dysonMorseRay_deriv_eq_phaseInverseGradient x ht hv₁ hMass₁ F.leftChart F.left_map F.left_source F.left_target
      hIdU F.local_left (abs_le.mpr hp₁) hκ (Or.inl rfl) hAsc₁ (hN s₁ p.2.1 hp.2.1)
    have hV₂ := norm_dysonMorseRay_deriv_eq_phaseInverseGradient x ht hv₂ hMass₂ F.rightChart F.right_map F.right_source F.right_target
      hIeU F.local_right (abs_le.mpr hp₂) hκ (Or.inl rfl) hAsc₂ (hN s₂ p.2.2 hp.2.2)
    exact (norm_signed_original_graph_residue_last_pair_quadratic_pullback_eq x G t _ _ cL κ hκ W Z₁ Z₂ _ _
      F.leftChart F.rightChart F.leftDirection F.rightDirection eW f₁ f₂ p
      (hBind₁ p.2.1 hp.2.1) (hBind₂ p.2.2 hp.2.2) hV₁ hV₂).le
  obtain ⟨hI,hB⟩ := quadraticPhase_last_pair_image_integrable_norm_le measurableSet_Ioi hκ hR le_rfl s₁ s₂ K L
    hLI hLB hPullM hDom
  rw [hRQ] at hI hB
  exact ⟨hI,hB⟩

end
end AggarwalHuang
