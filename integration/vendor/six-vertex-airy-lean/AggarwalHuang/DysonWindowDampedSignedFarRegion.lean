import AggarwalHuang.DysonWindowDampedSignedLocalFar
import AggarwalHuang.DysonWindowDampedSignedFarTiny
import AggarwalHuang.DysonDampedSignedFarAnnulus
import AggarwalHuang.FourRegionIntegralBound

/-! # The full ordinary damped graph--residue far region has a source-only logarithmic bound -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1800000

theorem dyson_halfPhase_window_damped_signed_graph_residue_far_region_integrable_log_five {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v u₁ v₁ u₂ v₂ A P : ℝ}
    (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=
      Real.pi*((k:ℝ)+1/2))
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hOrder : dysonGraphEdge t x u₂ v₂ ≤ dysonGraphEdge t x u₁ v₁)
    (hWindow₁ : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u v| ≤ 1/(24*P^4))
    (hWindow₂ : |dysonGraphEdge t x u₂ v₂-dysonGraphEdge t x u v| ≤ 1/(24*P^4))
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂|=(10000*P^10)⁻¹)
    (W Z : C(Ioi (0:ℝ),ℂ)) (hWU : ∀ q,0 < (W q).im) (hZU : ∀ r,0 < (Z r).im)
    (hWP : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)-(q.val:ℂ))
    (hZP : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(r.val:ℂ))
    {z₀ : ℂ} (hz₀ : 0 < z₀.im)
    (hEndpoint : finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x z₀=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+(((P^2)⁻¹:ℝ):ℂ)) (eW eZ : Bool) :
    let Q := 100*(P^2)⁻¹
    let T := {p : ℝ×ℝ | 0 < p.1 ∧ 0 < p.2 ∧ (Q < p.1 ∨ Q < p.2)}
    let F := dysonDampedSignedGraphResiduePhaseKernel x t (dysonGraphEdge t x u₁ v₁)
      (dysonGraphEdge t x u₂ v₂) W Z (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂) z₀ eW eZ
    IntegrableOn F T ((volume : Measure ℝ).prod volume) ∧
      (∫ p in T,‖F p‖ ∂((volume : Measure ℝ).prod volume)) ≤
        10000000000000000000000000000*Real.exp 2*(Real.log P)^5 := by
  intro Q T F
  let η := (P^2)⁻¹/10000
  let μ : Measure (ℝ×ℝ) := (volume : Measure ℝ).prod volume
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hP0 : 0 < P := by linarith only [hP]
  have hQ : 0 < Q := by dsimp only [Q];positivity
  have hη : 0 < η := by dsimp only [η];positivity
  have hLogP : 0 ≤ Real.log P := Real.log_nonneg hP1
  have hLogHalf : (1/2:ℝ) ≤ Real.log P := (source_phase_annulus_log_cutoff_bound hP).2
  have hStrict : dysonGraphEdge t x u₂ v₂ < dysonGraphEdge t x u₁ v₁ := by
    apply lt_of_le_of_ne hOrder
    intro h
    rw [h,sub_self,abs_zero] at hShift
    have hPos : 0 < (10000*P^10)⁻¹ := by positivity
    linarith only [hShift,hPos]
  obtain ⟨hBand₂,hBand₁,-⟩ := dyson_halfPhase_window_saddle_bands_and_distance x ht hv hMass k hHalf
    hv₂ hv₁ hMass₂ hMass₁ rfl rfl hP1 hN hInv hOrder hWindow₂ hWindow₁
  obtain ⟨hIA,hBA⟩ := dyson_halfPhase_window_damped_signed_graph_residue_local_far_integrable_log_four x ht hv hMass k hHalf
    hv₁ hv₂ hMass₁ hMass₂ hP hN hT hInv hA hAP hX ha hb hOrder hWindow₁ hWindow₂ hShift
    W Z hWU hZU hWP hZP hz₀ hEndpoint eW eZ
  obtain ⟨hIB,hBB⟩ := dyson_damped_signed_graph_residue_far_far_integrable_log_five x ht hv₁ hv₂ hMass₁ hMass₂ rfl rfl
    k k hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift hStrict W Z hWU hZU hWP hZP hz₀ hEndpoint eW eZ
  obtain ⟨hIC,hBC⟩ := dyson_damped_signed_graph_residue_far_annulus_integrable_log_five x ht hv₁ hv₂ hMass₁ hMass₂ rfl rfl
    k k hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift hStrict W Z hWU hZU hWP hZP hz₀ hEndpoint eW eZ
  obtain ⟨hID,hBD⟩ := dyson_halfPhase_window_damped_signed_graph_residue_far_tiny_integrable_log_four x ht hv hMass k hHalf
    hv₁ hv₂ hMass₁ hMass₂ hP hN hT hInv hA hAP hX ha hb hOrder hWindow₁ hWindow₂ hShift
    W Z hWU hZU hWP hZP hz₀ hEndpoint eW eZ
  let TA := Ioc 0 Q ×ˢ Ioi Q
  let TB := Ioi Q ×ˢ Ioi Q
  let TC := Ioi Q ×ˢ Ioc η Q
  let TD := Ioi Q ×ˢ Ioc 0 η
  have hAEq : (Ioo 0 Q ×ˢ Ioi Q)=ᵐ[μ] TA := Measure.set_prod_ae_eq Ioo_ae_eq_Ioc (show (Ioi Q : Set ℝ) =ᵐ[volume] Ioi Q from Filter.Eventually.of_forall (fun _ => Iff.rfl))
  have hDEq : (Ioi Q ×ˢ Ioo 0 η)=ᵐ[μ] TD := Measure.set_prod_ae_eq (show (Ioi Q : Set ℝ) =ᵐ[volume] Ioi Q from Filter.Eventually.of_forall (fun _ => Iff.rfl)) Ioo_ae_eq_Ioc
  have hIA' : IntegrableOn F TA μ := hIA.congr_set_ae hAEq.symm
  have hID' : IntegrableOn F TD μ := hID.congr_set_ae hDEq.symm
  have hBA' : (∫ p in TA,‖F p‖ ∂μ) ≤ 27924480000000000000000*Real.exp 2*(Real.log P)^4 :=
    (setIntegral_congr_set hAEq).symm.trans_le hBA
  have hBD' : (∫ p in TD,‖F p‖ ∂μ) ≤ 223395840000000000000000*Real.exp 2*(Real.log P)^4 :=
    (setIntegral_congr_set hDEq).symm.trans_le hBD
  have hUnion : TA ∪ TB ∪ TC ∪ TD=T := by
    ext p
    constructor
    · rintro (((hp|hp)|hp)|hp)
      · exact ⟨hp.1.1,hQ.trans hp.2,Or.inr hp.2⟩
      · exact ⟨hQ.trans hp.1,hQ.trans hp.2,Or.inl hp.1⟩
      · exact ⟨hQ.trans hp.1,hη.trans hp.2.1,Or.inl hp.1⟩
      · exact ⟨hQ.trans hp.1,hp.2.1,Or.inl hp.1⟩
    · rintro ⟨hp₁,hp₂,hFar⟩
      rcases hFar with hFar|hFar
      · by_cases hrQ : Q < p.2
        · exact Or.inl (Or.inl (Or.inr ⟨hFar,hrQ⟩))
        · by_cases hrη : η < p.2
          · exact Or.inl (Or.inr ⟨hFar,hrη,le_of_not_gt hrQ⟩)
          · exact Or.inr ⟨hFar,hp₂,le_of_not_gt hrη⟩
      · by_cases hqQ : Q < p.1
        · exact Or.inl (Or.inl (Or.inr ⟨hqQ,hFar⟩))
        · exact Or.inl (Or.inl (Or.inl ⟨⟨hp₁,le_of_not_gt hqQ⟩,hFar⟩))
  obtain ⟨hI,hB⟩ := integrableOn_four_union_integral_norm_le μ F
    (measurableSet_Ioc.prod measurableSet_Ioi) (measurableSet_Ioi.prod measurableSet_Ioi)
    (measurableSet_Ioi.prod measurableSet_Ioc) (measurableSet_Ioi.prod measurableSet_Ioc)
    hIA' hIB hIC hID' hBA' hBB hBC hBD'
  rw [hUnion] at hI hB
  have hLift : (Real.log P)^4 ≤ 2*(Real.log P)^5 := by
    have h := mul_nonneg (pow_nonneg hLogP 4) (by linarith only [hLogHalf] : 0 ≤ 2*Real.log P-1)
    nlinarith only [h]
  have hScaled := mul_le_mul_of_nonneg_left hLift
    (by positivity : 0 ≤ (27924480000000000000000+223395840000000000000000)*Real.exp 2)
  have hPos : 0 ≤ Real.exp 2*(Real.log P)^5 := by positivity
  exact ⟨hI,by nlinarith only [hB,hScaled,hPos]⟩

end
end AggarwalHuang
