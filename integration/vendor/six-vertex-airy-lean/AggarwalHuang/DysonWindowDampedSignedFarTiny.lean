import AggarwalHuang.DysonDampedSignedTinyAscentFar
import AggarwalHuang.ProductSetIntegralSwap
import AggarwalHuang.DysonLocalFarMorseFrames

/-! # Source-only construction of the far-descent and tiny-ascent strip -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1500000

theorem dyson_halfPhase_window_damped_signed_graph_residue_far_tiny_integrable_log_four {m : ℕ}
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
    let Q := (P^2)⁻¹/10000
    let F := dysonDampedSignedGraphResiduePhaseKernel x t (dysonGraphEdge t x u₁ v₁)
      (dysonGraphEdge t x u₂ v₂) W Z (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂) z₀ eW eZ
    IntegrableOn F (Ioi (100*(P^2)⁻¹) ×ˢ Ioo 0 Q) ((volume : Measure ℝ).prod volume) ∧
      (∫ p in Ioi (100*(P^2)⁻¹) ×ˢ Ioo 0 Q,‖F p‖ ∂((volume : Measure ℝ).prod volume)) ≤
        223395840000000000000000*Real.exp 2*(Real.log P)^4 := by
  intro Q F
  have hP0 : 0 < P := by linarith only [hP]
  obtain ⟨R,-,hBand₂,hBand₁⟩ := exists_dysonLocalFarMorseFrames_of_halfPhase_window x ht hv hMass k hHalf
    hv₂ hv₁ hMass₂ hMass₁ rfl rfl hP hN hT hInv hOrder hWindow₂ hWindow₁ hShift
  have hStrict : dysonGraphEdge t x u₂ v₂ < dysonGraphEdge t x u₁ v₁ := by
    apply lt_of_le_of_ne hOrder
    intro h
    rw [h,sub_self,abs_zero] at hShift
    have hPos : 0 < (10000*P^10)⁻¹ := by positivity
    linarith only [hShift,hPos]
  obtain ⟨hI,hB⟩ := dyson_damped_signed_graph_residue_tiny_ascent_far_integrable_log_four x ht hv₂ hv₁ hMass₂ hMass₁ k k hBand₂ hBand₁
    hP hN hT hInv hA hAP hX hb ha (by simpa only [abs_sub_comm] using hShift) hStrict R.leftChart R.left_map R.left_source R.left_target
    (I*R.leftDirection) (by rw [norm_mul,norm_I,R.left_unit];norm_num) (by rw [norm_mul,norm_I,R.left_unit];norm_num) R.radius_pos R.coefficient_pos
    (by calc dysonSaddleHessian x u₂ v₂*(I*R.leftDirection)^2= -(dysonSaddleHessian x u₂ v₂*R.leftDirection^2) := by rw [mul_pow,I_sq];ring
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
