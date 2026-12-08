import AggarwalHuang.DysonUndampedSignedLocalFar
import AggarwalHuang.DysonUndampedSignedTinyAscentFar
import AggarwalHuang.DysonLocalFarMorseFrames
import AggarwalHuang.ProductSetIntegralSwap

/-! # Source half-phase windows give both principal endpoint Morse strips -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1600000

theorem dyson_halfPhase_window_undamped_signed_graph_residue_local_far_integrable_log_eight {m : ℕ}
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
    (hZP : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (Z r)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+(r.val:ℂ))
    {z₀ : ℂ} (hz₀ : 0 < z₀.im)
    (hEndpoint : finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z₀=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(((P^2)⁻¹:ℝ):ℂ)) (eW eZ : Bool) :
    let Q := 100*(P^2)⁻¹
    let F := dysonUndampedSignedGraphResiduePhaseKernel x t (dysonGraphEdge t x u₁ v₁)
      W Z (stieltjesSpectralPoint u₁ v₁) z₀ eW eZ
    IntegrableOn F (Ioo 0 Q ×ˢ Ioi Q) ((volume : Measure ℝ).prod volume) ∧
      (∫ p in Ioo 0 Q ×ˢ Ioi Q,‖F p‖ ∂((volume : Measure ℝ).prod volume)) ≤
        1000000000000000000000000000000*(Real.log P)^8 := by
  intro Q F
  obtain ⟨-,R,hBand₂,hBand₁⟩ := exists_dysonLocalFarMorseFrames_of_halfPhase_window x ht hv hMass k hHalf
    hv₂ hv₁ hMass₂ hMass₁ rfl rfl hP hN hT hInv hOrder hWindow₂ hWindow₁ hShift
  exact dyson_undamped_signed_graph_residue_local_far_integrable_log_eight x ht hv₁ hv₂ hMass₁ hMass₂ k k hBand₁ hBand₂
    hP hN hT hInv hA hAP hX ha hb hShift.le R.leftChart R.left_map R.left_source R.left_target
    R.leftDirection (by rw [R.left_unit];norm_num) (by rw [R.left_unit];norm_num) R.radius_pos R.coefficient_pos
    (by simpa only [Complex.ofReal_neg] using R.left_hessian) R.scale R.local_left W Z hWU hZU hWP hZP hz₀ hEndpoint eW eZ

theorem dyson_halfPhase_window_undamped_signed_graph_residue_far_tiny_integrable_log_eight {m : ℕ}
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
    (hZP : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (Z r)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+(r.val:ℂ))
    {z₀ : ℂ} (hz₀ : 0 < z₀.im)
    (hEndpoint : finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z₀=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(((P^2)⁻¹:ℝ):ℂ)) (eW eZ : Bool) :
    let Q := (P^2)⁻¹/10000
    let F := dysonUndampedSignedGraphResiduePhaseKernel x t (dysonGraphEdge t x u₁ v₁)
      W Z (stieltjesSpectralPoint u₁ v₁) z₀ eW eZ
    IntegrableOn F (Ioi (100*(P^2)⁻¹) ×ˢ Ioo 0 Q) ((volume : Measure ℝ).prod volume) ∧
      (∫ p in Ioi (100*(P^2)⁻¹) ×ˢ Ioo 0 Q,‖F p‖ ∂((volume : Measure ℝ).prod volume)) ≤
        1000000000000000000000000000000*(Real.log P)^8 := by
  intro Q F
  obtain ⟨-,R,hBand₂,hBand₁⟩ := exists_dysonLocalFarMorseFrames_of_halfPhase_window x ht hv hMass k hHalf
    hv₂ hv₁ hMass₂ hMass₁ rfl rfl hP hN hT hInv hOrder hWindow₂ hWindow₁ hShift
  obtain ⟨hI,hB⟩ := dyson_undamped_signed_graph_residue_tiny_ascent_far_integrable_log_eight x ht hv₁ hv₂ hMass₁ hMass₂ k k hBand₁ hBand₂
    hP hN hT hInv hA hAP hX ha hb hShift.le R.leftChart R.left_map R.left_source R.left_target
    (I*R.leftDirection) (by rw [norm_mul,norm_I,R.left_unit];norm_num) (by rw [norm_mul,norm_I,R.left_unit];norm_num) R.radius_pos R.coefficient_pos
    (by calc dysonSaddleHessian x u₁ v₁*(I*R.leftDirection)^2= -(dysonSaddleHessian x u₁ v₁*R.leftDirection^2) := by rw [mul_pow,I_sq];ring
             _ = (R.coefficient:ℂ) := by rw [R.left_hessian,neg_neg])
    R.scale R.local_left Z W hZU hWU hZP hWP hz₀ hEndpoint eW eZ
  let T := Ioi (100*(P^2)⁻¹) ×ˢ Ioo 0 Q
  have hSet : Prod.swap ⁻¹' T=Ioo 0 Q ×ˢ Ioi (100*(P^2)⁻¹) := by
    ext p
    exact and_comm
  have hI' : IntegrableOn (fun p => F p.swap) (Prod.swap ⁻¹' T) ((volume : Measure ℝ).prod volume) := by
    rw [hSet]
    exact hI
  obtain ⟨hFinal,hEq⟩ := integrableOn_swap_and_integral_norm_eq (measurableSet_Ioi.prod measurableSet_Ioo) F hI'
  refine ⟨hFinal,?_⟩
  rw [hEq,hSet]
  exact hB

end
end AggarwalHuang
