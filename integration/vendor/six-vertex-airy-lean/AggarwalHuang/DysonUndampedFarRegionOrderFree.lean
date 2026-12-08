import AggarwalHuang.DysonWindowUndampedSignedFarRegion

/-! # Principal endpoint far bounds for either observation order -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1800000

theorem dyson_undamped_signed_graph_residue_far_region_integrable_log_eight_of_frame {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ A P : ℝ}
    (ht : 0 < t)
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
    (R : DysonLocalFarMorseFrame x t u₁ v₁ u₂ v₂ P)
    (W Z : C(Ioi (0:ℝ),ℂ)) (hWU : ∀ q,0 < (W q).im) (hZU : ∀ r,0 < (Z r).im)
    (hWP : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)-(q.val:ℂ))
    (hZP : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (Z r)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+(r.val:ℂ))
    {z₀ : ℂ} (hz₀ : 0 < z₀.im)
    (hEndpoint : finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z₀=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(((P^2)⁻¹:ℝ):ℂ)) (eW eZ : Bool) :
    let Q := 100*(P^2)⁻¹
    let T := {p : ℝ×ℝ | 0 < p.1 ∧ 0 < p.2 ∧ (Q < p.1 ∨ Q < p.2)}
    let F := dysonUndampedSignedGraphResiduePhaseKernel x t (dysonGraphEdge t x u₁ v₁)
      W Z (stieltjesSpectralPoint u₁ v₁) z₀ eW eZ
    IntegrableOn F T ((volume : Measure ℝ).prod volume) ∧
      (∫ p in T,‖F p‖ ∂((volume : Measure ℝ).prod volume)) ≤
        4000000000000000000000000000000000000*(Real.log P)^8 := by
  intro Q T F
  let η := (P^2)⁻¹/10000
  let μ : Measure (ℝ×ℝ) := (volume : Measure ℝ).prod volume
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hP0 : 0 < P := by linarith only [hP]
  have hQ : 0 < Q := by dsimp only [Q];positivity
  have hη : 0 < η := by dsimp only [η];positivity
  have hLogP : 0 ≤ Real.log P := Real.log_nonneg hP1
  have hWEndpoint := dyson_band_affine_phase_lift_saddle_endpoint x ht hv₁ hMass₁ k₁
    (hBand₁.trans_lt (by norm_num)) (-1) W hWU (fun q => by rw [hWP];push_cast;ring)
  have hZEndpoint := dyson_band_affine_phase_lift_saddle_endpoint x ht hv₁ hMass₁ k₁
    (hBand₁.trans_lt (by norm_num)) 1 Z hZU (fun q => by simpa only [Complex.ofReal_one,mul_one] using hZP q)
  obtain ⟨hIA,hBA⟩ := dyson_undamped_signed_graph_residue_local_far_integrable_log_eight x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂
    hP hN hT hInv hA hAP hX ha hb hShift R.leftChart R.left_map R.left_source R.left_target
    R.leftDirection (by rw [R.left_unit];norm_num) (by rw [R.left_unit];norm_num) R.radius_pos R.coefficient_pos
    (by simpa only [Complex.ofReal_neg] using R.left_hessian) R.scale R.local_left W Z hWU hZU hWP hZP hz₀ hEndpoint eW eZ
  obtain ⟨hIB,hBB⟩ := dyson_undamped_signed_graph_residue_far_integrable_integral_norm_le x ht hv₁ hv₂ hMass₁ hMass₂
    k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift W Z hWU hZU hWP hZP hWEndpoint hZEndpoint hz₀ hEndpoint eW eZ
  have hIB' : IntegrableOn F (Ioi Q ×ˢ Ioi Q) μ := by
    simpa only [F,Q,μ,IntegrableOn,Measure.prod_restrict] using hIB
  have hBB' : (∫ p in Ioi Q ×ˢ Ioi Q,‖F p‖ ∂μ) ≤
      1000000000000000000000000000000000000*(Real.log P)^8 := by
    simpa only [F,Q,μ,Measure.prod_restrict] using hBB
  obtain ⟨hIC,hBC⟩ := dyson_undamped_signed_graph_residue_far_annulus_integrable_log_eight x ht hv₁ hv₂ hMass₁ hMass₂
    k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift W Z hWU hZU hWP hZP hWEndpoint hZEndpoint hz₀ hEndpoint eW eZ
  obtain ⟨hIDSwap,hBDSwap⟩ := dyson_undamped_signed_graph_residue_tiny_ascent_far_integrable_log_eight x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂
    hP hN hT hInv hA hAP hX ha hb hShift R.leftChart R.left_map R.left_source R.left_target
    (I*R.leftDirection) (by rw [norm_mul,norm_I,R.left_unit];norm_num) (by rw [norm_mul,norm_I,R.left_unit];norm_num) R.radius_pos R.coefficient_pos
    (by calc dysonSaddleHessian x u₁ v₁*(I*R.leftDirection)^2= -(dysonSaddleHessian x u₁ v₁*R.leftDirection^2) := by rw [mul_pow,I_sq];ring
             _ = (R.coefficient:ℂ) := by rw [R.left_hessian,neg_neg])
    R.scale R.local_left Z W hZU hWU hZP hWP hz₀ hEndpoint eW eZ
  let TDopen := Ioi Q ×ˢ Ioo 0 η
  have hSwapSet : Prod.swap ⁻¹' TDopen=Ioo 0 η ×ˢ Ioi Q := by ext p;exact and_comm
  have hIDSwap' : IntegrableOn (fun p => F p.swap) (Prod.swap ⁻¹' TDopen) μ := by rw [hSwapSet];exact hIDSwap
  obtain ⟨hID,hEqD⟩ := integrableOn_swap_and_integral_norm_eq (measurableSet_Ioi.prod measurableSet_Ioo) F hIDSwap'
  have hBD : (∫ p in TDopen,‖F p‖ ∂μ) ≤ 1000000000000000000000000000000*(Real.log P)^8 := by
    rw [hEqD,hSwapSet]
    exact hBDSwap
  let TA := Ioc 0 Q ×ˢ Ioi Q
  let TB := Ioi Q ×ˢ Ioi Q
  let TC := Ioi Q ×ˢ Ioc η Q
  let TD := Ioi Q ×ˢ Ioc 0 η
  have hAEq : (Ioo 0 Q ×ˢ Ioi Q)=ᵐ[μ] TA := Measure.set_prod_ae_eq Ioo_ae_eq_Ioc ae_eq_rfl
  have hDEq : (Ioi Q ×ˢ Ioo 0 η)=ᵐ[μ] TD := Measure.set_prod_ae_eq ae_eq_rfl Ioo_ae_eq_Ioc
  have hIA' : IntegrableOn F TA μ := hIA.congr_set_ae hAEq.symm
  have hID' : IntegrableOn F TD μ := hID.congr_set_ae hDEq.symm
  have hBA' : (∫ p in TA,‖F p‖ ∂μ) ≤ 1000000000000000000000000000000*(Real.log P)^8 :=
    (setIntegral_congr_set hAEq).symm.trans_le hBA
  have hBD' : (∫ p in TD,‖F p‖ ∂μ) ≤ 1000000000000000000000000000000*(Real.log P)^8 :=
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
    hIA' hIB' hIC hID' hBA' hBB' hBC hBD'
  rw [hUnion] at hI hB
  have hPos : 0 ≤ (Real.log P)^8 := pow_nonneg hLogP 8
  exact ⟨hI,by nlinarith only [hB,hPos]⟩

theorem dyson_halfPhase_window_undamped_signed_graph_residue_far_region_integrable_log_eight_order_free {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v u₁ v₁ u₂ v₂ A P : ℝ}
    (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=
      Real.pi*((k:ℝ)+1/2))
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hWindow₁ : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u v| ≤ 1/(24*P^4))
    (hWindow₂ : |dysonGraphEdge t x u₂ v₂-dysonGraphEdge t x u v| ≤ 1/(24*P^4))
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂|=(10000*P^10)⁻¹)
    (W Z : C(Ioi (0:ℝ),ℂ)) (hWU : ∀ q,0 < (W q).im) (hZU : ∀ r,0 < (Z r).im)
    (hWP : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)-(q.val:ℂ))
    (hZP : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (Z r)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+(r.val:ℂ))
    {z₀ : ℂ} (hz₀ : 0 < z₀.im)
    (hEndpoint : finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z₀=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(((P^2)⁻¹:ℝ):ℂ)) (eW eZ : Bool) :
    let Q := 100*(P^2)⁻¹
    let T := {p : ℝ×ℝ | 0 < p.1 ∧ 0 < p.2 ∧ (Q < p.1 ∨ Q < p.2)}
    let F := dysonUndampedSignedGraphResiduePhaseKernel x t (dysonGraphEdge t x u₁ v₁)
      W Z (stieltjesSpectralPoint u₁ v₁) z₀ eW eZ
    IntegrableOn F T ((volume : Measure ℝ).prod volume) ∧
      (∫ p in T,‖F p‖ ∂((volume : Measure ℝ).prod volume)) ≤
        4000000000000000000000000000000000000*(Real.log P)^8 := by
  by_cases hOrder : dysonGraphEdge t x u₂ v₂ ≤ dysonGraphEdge t x u₁ v₁
  · exact dyson_halfPhase_window_undamped_signed_graph_residue_far_region_integrable_log_eight x ht hv hMass k hHalf
      hv₁ hv₂ hMass₁ hMass₂ hP hN hT hInv hA hAP hX ha hb hOrder hWindow₁ hWindow₂ hShift
      W Z hWU hZU hWP hZP hz₀ hEndpoint eW eZ
  · have hab : dysonGraphEdge t x u₁ v₁ ≤ dysonGraphEdge t x u₂ v₂ := (lt_of_not_ge hOrder).le
    obtain ⟨Frame,-,hBand₁,hBand₂⟩ := exists_dysonLocalFarMorseFrames_of_halfPhase_window x ht hv hMass k hHalf
      hv₁ hv₂ hMass₁ hMass₂ rfl rfl hP hN hT hInv hab hWindow₁ hWindow₂
      (by simpa only [abs_sub_comm] using hShift)
    exact dyson_undamped_signed_graph_residue_far_region_integrable_log_eight_of_frame x ht hv₁ hv₂ hMass₁ hMass₂ k k hBand₁ hBand₂
      hP hN hT hInv hA hAP hX ha hb hShift.le Frame W Z hWU hZU hWP hZP hz₀ hEndpoint eW eZ

theorem dyson_halfPhase_window_undamped_graph_residue_far_region_integrable_log_eight_order_free {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v u₁ v₁ u₂ v₂ A P : ℝ}
    (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=
      Real.pi*((k:ℝ)+1/2))
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hWindow₁ : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u v| ≤ 1/(24*P^4))
    (hWindow₂ : |dysonGraphEdge t x u₂ v₂-dysonGraphEdge t x u v| ≤ 1/(24*P^4))
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂|=(10000*P^10)⁻¹)
    (W Z : C(Ioi (0:ℝ),ℂ)) (hWU : ∀ q,0 < (W q).im) (hZU : ∀ r,0 < (Z r).im)
    (hWP : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)-(q.val:ℂ))
    (hZP : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (Z r)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+(r.val:ℂ))
    {z₀ : ℂ} (hz₀ : 0 < z₀.im)
    (hEndpoint : finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z₀=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(((P^2)⁻¹:ℝ):ℂ)) :
    let Q := 100*(P^2)⁻¹
    let T := {p : ℝ×ℝ | 0 < p.1 ∧ 0 < p.2 ∧ (Q < p.1 ∨ Q < p.2)}
    let F := dysonUndampedGraphResiduePhaseKernel x t (dysonGraphEdge t x u₁ v₁)
      W Z (stieltjesSpectralPoint u₁ v₁) z₀
    IntegrableOn F T ((volume : Measure ℝ).prod volume) ∧
      (∫ p in T,‖F p‖ ∂((volume : Measure ℝ).prod volume)) ≤
        4000000000000000000000000000000000000*(Real.log P)^8 := by
  simpa only [dysonUndampedSignedGraphResiduePhaseKernel_false_false] using
    dyson_halfPhase_window_undamped_signed_graph_residue_far_region_integrable_log_eight_order_free x ht hv hMass k hHalf
      hv₁ hv₂ hMass₁ hMass₂ hP hN hT hInv hA hAP hX ha hb hWindow₁ hWindow₂ hShift
      W Z hWU hZU hWP hZP hz₀ hEndpoint false false

end
end AggarwalHuang
